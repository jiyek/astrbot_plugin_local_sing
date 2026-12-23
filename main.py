"""本地曲库唱歌：随机选一首，或者按用户点名的曲子发对应文件。

歌曲以 WAV/MP3 等音频文件放在 ``songs/`` 目录，首次发送时转码成 MP3 缓存到
插件数据目录，原始文件继续用作曲库。找不到点名歌曲时使用人格化台词。
"""

from __future__ import annotations

import asyncio
import difflib
import hashlib
import inspect
import os
import random
import re
import stat
import time
import unicodedata
from collections import Counter, OrderedDict
from collections.abc import AsyncIterator, Callable
from contextlib import aclosing
from html import escape as _escape
from pathlib import Path
from urllib.parse import quote
from uuid import uuid4

import astrbot.api.message_components as Comp
import imageio_ffmpeg
from astrbot.api import AstrBotConfig, logger
from astrbot.api.event import AstrMessageEvent, MessageEventResult, filter
from astrbot.api.star import Context, Star, StarTools

_SUPPORTED_SUFFIXES = {".wav", ".mp3", ".flac", ".m4a", ".ogg"}
_UNSAFE_FILENAME = re.compile(r'[<>:"/\\|?*\x00-\x1f\x7f-\x9f]')
_DEVICE_FILENAME = re.compile(
    r"(?:CON|PRN|AUX|NUL|CONIN\$|CONOUT\$|(?:COM|LPT)[1-9¹²³])", re.I
)
_CACHE_FILENAME = re.compile(r".+_(?:128k|192k|320k)_[a-f0-9]{24}\.mp3")
_MAX_TRACKED_SESSIONS = 512
_UPLOAD_CHUNK = 1024 * 1024
_UPLOAD_LIMIT = 512 * _UPLOAD_CHUNK
_PREPARATION_FAILED = "这首歌暂时没准备好，稍后再试吧"
_TRACK_PREFIX_RE = re.compile(r"^\d+[\s._-]*")
_WANT_TO_HEAR = r"(?:我)?(?:想要?|要)听(?:听)?"
_REQUEST_RE = re.compile(
    r"^(?:(?:小助手|机器人|bot)[\s，,、:：]*)?"
    r"(?:(?:现在|今晚|今天)\s*)?"
    r"(?:(?P<please>请|麻烦|拜托)[\s，,]*)?(?:(?P<you>你)\s*)?"
    r"(?:(?P<modal>能不能|可不可以|能否|可以|能)\s*)?"
    r"(?:(?P<for_me>给我|帮我|替我)\s*)?(?:(?:随便|随机)\s*)?"
    r"(?:"
    r"(?P<direct>"
    rf"(?:{_WANT_TO_HEAR}\s*(?:你\s*)?)?"
    r"(?:唱歌(?=\s|[:：])|唱(?:\s*(?:一首|一曲|首|两句|几句|一段|一下|一遍|一个|个|唱))?)"
    r"|哼\s*(?:一首|一段|几句)"
    rf"|点歌|(?:{_WANT_TO_HEAR}|来|放|播放|点|听|整)\s*(?:一首|首|一曲)"
    r")"
    rf"|{_WANT_TO_HEAR}|(?:来|放)\s*点儿?|播放|放"
    r")",
    re.IGNORECASE,
)
_REQUEST_END_RE = re.compile(
    r"[\s，,]*(?:唱?给(?:我|我们|大家)听(?:听|一下)?|来听听|听听看|听听|听一下|一遍)?"
    r"\s*(?:好不好|行不行|可以吗|好吗|好么|行吗|能吗|[吗么嘛吧呗呀啊呢啦哦了])?$"
)
_GENERIC_RE = re.compile(
    r"(?:(?:随便|随机|任意|好听|(?:你)?(?:最)?(?:喜欢|拿手|擅长))(?:的)?\s*)?"
    r"(?:(?:日语|日文|中文|英文|国语|粤语|二次元|动漫|摇滚|acg)(?:的)?\s*)?"
    r"(?:歌(?:曲)?|曲子?|音乐)?|(?:都行|你(?:来)?选|你决定)",
    re.IGNORECASE,
)
_GENERIC_PURPOSE_RE = re.compile(
    r"(?:歌(?:曲)?|曲子?|音乐)\s*[,，、]?\s*"
    r"(?:(?:活跃|调动|调节|烘托)(?:一下|下)?(?:气氛|氛围)|"
    r"放松(?:一下|下)?|解解?闷|暖场|助兴|哄我睡(?:觉)?)"
)
_NON_TITLE_RE = re.compile(
    r"^(?:"
    r"(?:更多|很多|好多|不同|其他|别的|所有)(?:的)?(?:歌(?:曲)?|曲子?|音乐)"
    r"|的?(?:什么|啥|哪些|哪[一几]?首|多少|几首)(?:的)?(?:歌(?:曲)?|曲子?|音乐)?$"
    r"|(?:歌(?:曲)?|曲子?|音乐)\s*"
    r"(?:时|的(?:时候|声音|样子|功能)|功能|"
    r"挺|好听|难听|不错|如何|是|怎么|这[个种]|还(?:能|会|是)|不(?:是|会|能)|"
    r"让|能|会|可以|要|有|都|也|真|很|太)"
    r"|得(?:真|很|太|好听|难听|不错|怎么样|如何)"
    r"|(?:过|完|了)(?=[《〈「『“\"]|(?:这|那|一|几)首)"
    r"|(?:过|完|了|这首歌|那首歌|它|诗(?:词|歌)?|故事|播客|相声|白噪音)$"
    r")"
)
_NON_REQUEST_RE = re.compile(
    r"^(?:"
    r"(?:唱|点)歌?(?:的|得|地)"
    r"|(?:唱|点)歌(?:比赛|大赛|节目|活动|教程|技巧|方法|"
    r"功能|系统|平台|台|什么意思|怎么|为什么|"
    r"真好|好听(?!的)|难听|不错)"
    r")"
)
_TITLE_QUOTES = {"《": "》", "〈": "〉", "「": "」", "『": "』", "“": "”", '"': '"'}
_END_PUNCTUATION = " \t\r\n，,。．.！？!?～~…"


# 看板上的快捷入口：GET /api/plug/astrbot_plugin_local_sing/open-songs
_OPEN_FOLDER_ROUTE = "/astrbot_plugin_local_sing/open-songs"

# 点不到歌时的回应（{title} 是用户点的名字）
_MISS_LINES = (
    "「{title}」？曲库里没有这首……换一首",
    "没有，你倒是会挑，可惜我没录过",
    "……不在曲库\n想听的话，挑一首我有的",
    "这首我没有，挑首我有的吧",
)

# 内置歌曲别名映射（可在配置 song_aliases 中自定义追加）
_BUILTIN_ALIASES: dict[str, str] = {}


class SingError(RuntimeError):
    """Raised when a song cannot be prepared for delivery."""

    def __init__(self, detail: str, *, public_message: str = _PREPARATION_FAILED):
        super().__init__(detail)
        self.public_message = public_message


class UploadError(ValueError):
    """Carry a fixed validation message for the library page."""


class _AddressedFilter(filter.CustomFilter):
    """Only handle messages aimed at the bot."""

    def filter(self, event: AstrMessageEvent, cfg: AstrBotConfig) -> bool:
        return not event.get_extra("_consumed_wake_prefix") and (
            event.is_private_chat() or event.is_at_or_wake_command
        )


async def _file_io[T, **P](
    operation: Callable[P, T], /, *args: P.args, **kwargs: P.kwargs
) -> T:
    """Finish a worker's filesystem operation before cancellation can clean its files.

    Args:
        operation: Blocking file operation.
        args: Positional arguments for the operation.
        kwargs: Keyword arguments for the operation.

    Returns:
        The result returned by the worker.
    """
    worker = asyncio.create_task(asyncio.to_thread(operation, *args, **kwargs))
    try:
        return await asyncio.shield(worker)
    except asyncio.CancelledError:
        while not worker.done():
            try:
                await asyncio.shield(worker)
            except asyncio.CancelledError:
                continue
            except Exception:
                break
        if not worker.cancelled():
            worker.exception()
        raise


def _normalize(text: str) -> str:
    """Normalize width, case and punctuation for song matching."""
    folded = unicodedata.normalize("NFKC", text).casefold()
    return "".join(char for char in folded if char.isalnum())


def _title_of(song: Path) -> str:
    title = _TRACK_PREFIX_RE.sub("", song.stem).strip()
    return title or song.stem


def _title_score(query: str, title: str, *, exact_only: bool) -> float:
    """Rank exact names, title fragments and close spellings in that order."""
    if query == title:
        return 1.0
    if exact_only or min(len(query), len(title)) < 2:
        return 0.0
    if query in title:
        return 0.92
    return difflib.SequenceMatcher(None, query, title).ratio() * 0.91


def _find_by_fragment(fragment: str, songs: list[Path]) -> Path | None:
    needle = _normalize(fragment)
    if not needle:
        return None
    for song in songs:
        if needle in _normalize(_title_of(song)):
            return song
    return None


def _match_song(
    request: str,
    songs: list[Path],
    aliases: dict[str, str] | None = None,
    *,
    exact_only: bool = False,
) -> tuple[Path, float] | None:
    """Return the strongest unambiguous catalog match and its score."""
    query = _normalize(request)
    if not query:
        return None
    scores = {
        song: _title_score(query, _normalize(_title_of(song)), exact_only=exact_only)
        for song in songs
    }
    for alias, fragment in (aliases or {}).items():
        score = min(0.98, _title_score(query, _normalize(alias), exact_only=exact_only))
        if score < 0.75:
            continue
        target = _find_by_fragment(fragment, songs)
        if target is not None:
            scores[target] = max(scores[target], score)
    best_score = max(scores.values(), default=0.0)
    if best_score < 0.75:
        return None
    best_songs = [song for song, score in scores.items() if score == best_score]
    if len({_normalize(_title_of(song)) for song in best_songs}) > 1:
        return None
    return best_songs[0], best_score


def _strip_title_quotes(title: str) -> str:
    """Remove a matched pair of song-title delimiters."""
    closer = _TITLE_QUOTES.get(title[:1])
    return title[1:-1].strip() if closer and title.endswith(closer) else title


def _parse_sing_request(
    text: str,
    songs: list[Path],
    aliases: dict[str, str],
) -> tuple[str, tuple[Path, float] | None] | None:
    """Recognize a standalone song name or a request headed by a music cue.

    Args:
        text: The current message text.
        songs: The current catalog snapshot.
        aliases: Alternate names mapped to song title fragments.

    Returns:
        The requested title and match, with an empty title for random playback.
        Returns None when the message can pass through to the conversation.
    """
    standalone = _strip_title_quotes(text.rstrip(_END_PUNCTUATION))
    if matched := _match_song(standalone, songs, aliases, exact_only=True):
        return standalone, matched
    if _NON_REQUEST_RE.match(text):
        # "唱歌比赛", "点歌台" or "唱的什么歌" are conversation, not a request.
        return None

    lead = _REQUEST_RE.match(text)
    if lead is None or (lead["you"] and re.search(rf"你\s*{_WANT_TO_HEAR}", lead[0])):
        return None
    if lead["direct"] and _NON_REQUEST_RE.match(text[lead.start("direct") :]):
        return None

    raw_title = text[lead.end() :].lstrip(" \t:：").rstrip(_END_PUNCTUATION)
    title = _REQUEST_END_RE.sub("", raw_title).strip()
    song_marker = re.fullmatch(r"(.+?)(?:这|那)首歌", title)
    if song_marker:
        title = song_marker[1].rstrip()
    if title[:1] in _TITLE_QUOTES:
        unquoted = _strip_title_quotes(title)
        if unquoted == title or not _normalize(unquoted):
            return None
        return unquoted, _match_song(unquoted, songs, aliases)

    # Check a full catalog name before interpreting a final character as a particle.
    for candidate in dict.fromkeys((raw_title, title)):
        if matched := _match_song(candidate, songs, aliases, exact_only=True):
            return candidate, matched

    if _GENERIC_RE.fullmatch(title) or _GENERIC_PURPOSE_RE.fullmatch(title):
        if not title and not lead["direct"]:
            return None
        if (
            lead["direct"] in {"唱", "唱歌"}
            and title in {"", "歌", "歌曲"}
            and not (lead["please"] or lead["for_me"])
            and "给我听" not in raw_title
            and (
                lead["modal"]
                or (lead["you"] and text.endswith(("吗", "么", "嘛", "了", "?", "？")))
            )
        ):
            return None
        return "", None

    description = (
        "歌" + title if (lead["direct"] or "").endswith(("唱歌", "点歌")) else title
    )
    if _NON_TITLE_RE.match(description) or re.search(r"[，,。？！?!；;\r\n]", title):
        return None
    matched = _match_song(title, songs, aliases)
    if matched or lead["direct"] or song_marker:
        return title, matched
    return None


def _strip_command(text: str) -> str:
    """去掉指令前缀（“/唱歌”“唱歌”“sing”等），只留参数。"""
    stripped = re.sub(r"^[/／!！]\s*", "", text.strip())
    for name in ("唱一首", "唱歌", "来首歌", "sing"):
        if stripped.lower().startswith(name.lower()):
            return stripped[len(name) :].strip()
    return stripped


class LocalSingPlugin(Star):
    """Let users ask the bot to sing a random song or a specific one."""

    def __init__(self, context: Context, config: AstrBotConfig) -> None:
        super().__init__(context)
        self.config = config
        self.enabled = self._as_bool(config.get("enabled", True))
        self.send_mode = str(config.get("send_mode", "file") or "file").strip()
        if self.send_mode not in {"file", "record"}:
            self.send_mode = "file"
        self.bitrate = str(config.get("mp3_bitrate", "192k") or "192k").strip()
        if self.bitrate not in {"128k", "192k", "320k"}:
            self.bitrate = "192k"
        self.avoid_repeat = self._as_bool(config.get("avoid_repeat", True))
        self.cooldown_seconds = self._as_float(
            config.get("cooldown_seconds", 0),
            0.0,
            0.0,
            120.0,
        )
        self.miss_reply = str(config.get("miss_reply", "") or "").strip()
        self.aliases = self._build_aliases(config.get("song_aliases", {}))

        root = Path(__file__).resolve().parent
        configured_dir = str(config.get("songs_dir", "") or "").strip()
        if configured_dir:
            songs_dir = Path(configured_dir).expanduser()
            if not songs_dir.is_absolute():
                songs_dir = root / songs_dir
        else:
            songs_dir = root / "songs"
        self._songs_dir = songs_dir
        self._cache_dir = StarTools.get_data_dir("astrbot_plugin_local_sing") / "cache"
        self._songs_dir.mkdir(parents=True, exist_ok=True)
        self._cache_dir.mkdir(parents=True, exist_ok=True)
        try:
            max_cache_mb = int(config.get("max_cache_mb", 256))
        except (ValueError, TypeError, OverflowError):
            max_cache_mb = 256
        self._cache_limit = max(1, max_cache_mb) * 1024**2
        self._cache_in_use: Counter[Path] = Counter()
        self._cache_prune_pending = False
        self._last_song: OrderedDict[str, str] = OrderedDict()
        self._last_time: OrderedDict[str, float] = OrderedDict()
        self._inflight_sessions: set[str] = set()
        self._convert_lock = asyncio.Lock()
        self._ffmpeg = self._find_ffmpeg()
        if not self._ffmpeg:
            logger.warning(
                "[LocalSing] ffmpeg unavailable; only original MP3 files can be sent"
            )
        self._register_open_folder_api()

    async def initialize(self) -> None:
        async with self._convert_lock:
            self._cache_prune_pending = await _file_io(
                self._prune_cache, set(self._cache_in_use)
            )

    def _register_open_folder_api(self) -> None:
        """注册看板接口：曲库管理页（查看目录、上传新歌）。"""
        try:
            # 重载后旧实例注册的路由不会自动清掉，先按路由清一遍再注册，
            # 否则 GET 会命中上一次重载留下的旧 handler。
            apis = getattr(self.context, "registered_web_apis", None)
            if isinstance(apis, list):
                apis[:] = [entry for entry in apis if entry[0] != _OPEN_FOLDER_ROUTE]
            self.context.register_web_api(
                _OPEN_FOLDER_ROUTE,
                self._songs_page,
                ["GET", "POST"],
                "本地曲库管理页",
            )
        except Exception as exc:  # noqa: BLE001 - 老版本 AstrBot 没有这个接口
            logger.warning("[LocalSing] 注册「曲库管理页」失败: %s", exc)

    async def _songs_page(self, **_: object):
        """曲库管理页：列出现有歌曲，并支持直接上传新歌。"""
        try:
            from quart import request  # 看板提供的 Quart 兼容层
        except Exception:  # noqa: BLE001 - 没有兼容层就退化
            return {"status": "error", "message": "当前 AstrBot 版本不支持曲库页面"}

        try:
            from starlette.responses import HTMLResponse, RedirectResponse
        except Exception:  # noqa: BLE001
            return {"status": "error", "message": "缺少 starlette 响应组件"}

        if request.method == "POST":
            saved, failed, error = await self._save_uploads(request)
            query = f"?saved={saved}&failed={failed}"
            if error:
                query += f"&error={quote(error)}"
            return RedirectResponse(f"{request.path}{query}", status_code=303)

        return HTMLResponse(
            await asyncio.to_thread(
                self._render_songs_page,
                saved=request.args.get("saved"),
                failed=request.args.get("failed"),
                error=request.args.get("error"),
            ),
        )

    async def _save_uploads(self, request) -> tuple[int, int, str]:
        """把上传的文件存进曲库目录，返回 (成功数, 失败数, 错误说明)。"""
        saved = 0
        failed = 0
        notices: list[str] = []
        try:
            uploads = await request.files
        except Exception:
            logger.exception("[LocalSing] Could not read the upload request")
            return 0, 1, "读取上传内容失败，请重新选择文件"
        for item in uploads.getlist("files"):
            name = str(getattr(item, "filename", "") or "")
            try:
                if (
                    not name
                    or name.startswith(".")
                    or name != name.strip()
                    or name.endswith(".")
                    or _UNSAFE_FILENAME.search(name)
                    or _DEVICE_FILENAME.fullmatch(name.split(".", 1)[0].rstrip())
                ):
                    raise UploadError("文件名无效，请使用普通歌曲文件名")
                if Path(name).suffix.lower() not in _SUPPORTED_SUFFIXES:
                    raise UploadError("文件格式不受支持")
                await self._save_stream(item, self._songs_dir / name)
                saved += 1
            except FileExistsError:
                failed += 1
                notices.append("已有同名歌曲，请改名后再上传")
            except UploadError as exc:
                failed += 1
                notices.append(str(exc))
            except Exception:
                logger.exception("[LocalSing] Could not save an uploaded song")
                failed += 1
                notices.append("保存失败，请检查曲库目录权限或磁盘空间")
        if saved:
            logger.info("[LocalSing] Saved %d uploaded songs", saved)
        return saved, failed, "，".join(dict.fromkeys(notices))

    @staticmethod
    async def _save_stream(upload, destination: Path) -> None:
        """把上传内容分块写到磁盘，兼容 Starlette UploadFile 和 quart FileStorage。"""
        if await asyncio.to_thread(os.path.lexists, destination):
            raise FileExistsError(destination)
        reader = getattr(upload, "read", None)
        if not callable(reader):
            raise UploadError("上传对象不可读")
        async_reader = inspect.iscoroutinefunction(reader)
        seek = getattr(upload, "seek", None)
        if callable(seek):
            try:
                result = (
                    await seek(0)
                    if inspect.iscoroutinefunction(seek)
                    else await _file_io(seek, 0)
                )
                if inspect.isawaitable(result):
                    await result
            except Exception:
                pass

        temp = destination.with_name(f".song-upload-{uuid4().hex}.uploading")
        owned = False

        def append(chunk: bytes) -> None:
            nonlocal owned
            with temp.open("ab" if owned else "xb") as output:
                owned = True
                output.write(chunk)

        total = 0
        try:
            while True:
                chunk = (
                    await reader(_UPLOAD_CHUNK)
                    if async_reader
                    else await _file_io(reader, _UPLOAD_CHUNK)
                )
                if inspect.isawaitable(chunk):
                    chunk = await chunk
                if not chunk:
                    break
                total += len(chunk)
                if total > _UPLOAD_LIMIT:
                    raise UploadError("单个文件超过 512 MB")
                await _file_io(append, chunk)
            if not total:
                raise UploadError("上传文件为空")
            # Windows rename and POSIX hard linking both publish a complete file exclusively.
            if os.name == "nt":
                await _file_io(temp.rename, destination)
            else:
                await _file_io(destination.hardlink_to, temp)
        finally:
            if owned:
                try:
                    await _file_io(temp.unlink, missing_ok=True)
                except OSError:
                    logger.exception("[LocalSing] Could not remove a temporary upload")

    def _render_songs_page(
        self,
        saved: str | None = None,
        failed: str | None = None,
        error: str | None = None,
    ) -> str:
        """渲染曲库管理页的 HTML。"""
        songs = self._songs()
        total = 0
        rows: list[str] = []
        for song in songs:
            try:
                stat = song.stat()
                size = stat.st_size
                modified = time.strftime(
                    "%Y-%m-%d %H:%M", time.localtime(stat.st_mtime)
                )
            except OSError:
                size, modified = 0, "-"
            total += size
            rows.append(
                f"<tr><td>{_escape(_title_of(song))}</td><td>{_escape(song.name)}</td><td>{size / 1024 / 1024:.1f} MB</td><td>{modified}</td></tr>",
            )

        banner = ""
        if saved and len(saved) <= 9 and saved.isdecimal() and int(saved) > 0:
            banner += f'<p class="ok">已上传 {int(saved)} 首，立即可点。</p>'
        if failed and len(failed) <= 9 and failed.isdecimal() and int(failed) > 0:
            banner += f'<p class="warn">{int(failed)} 个文件未上传</p>'
        if error:
            banner += f'<p class="warn">{_escape(error)}</p>'

        accept = ",".join(sorted(_SUPPORTED_SUFFIXES))
        table = (
            "\n".join(rows)
            or '<tr><td colspan="4" class="empty">曲库还是空的</td></tr>'
        )
        return f"""<!doctype html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>本地曲库</title>
<style>
  body {{ font-family: system-ui, -apple-system, "Segoe UI", sans-serif; margin: 0; padding: 24px;
         background: #faf7f8; color: #2b2326; }}
  h1 {{ font-size: 20px; margin: 0 0 4px; }}
  .sub {{ color: #7b6f74; font-size: 13px; margin-bottom: 18px; }}
  code {{ background: #efe7ea; padding: 2px 6px; border-radius: 4px; font-size: 12px;
          word-break: break-all; }}
  .card {{ background: #fff; border: 1px solid #e8dfe3; border-radius: 10px; padding: 16px;
           margin-bottom: 16px; }}
  form {{ display: flex; gap: 10px; align-items: center; flex-wrap: wrap; }}
  button {{ background: #b3305a; color: #fff; border: 0; border-radius: 6px; padding: 8px 16px;
            cursor: pointer; font-size: 14px; }}
  button:hover {{ background: #992748; }}
  table {{ width: 100%; border-collapse: collapse; font-size: 13px; }}
  th, td {{ text-align: left; padding: 7px 8px; border-bottom: 1px solid #f0e8eb; }}
  th {{ color: #7b6f74; font-weight: 600; }}
  .ok {{ color: #1b7f4b; }} .warn {{ color: #b3541e; }} .empty {{ color: #9a8f94; }}
</style>
</head>
<body>
  <h1>本地曲库</h1>
  <p class="sub">{len(songs)} 首 · 共 {total / 1024 / 1024:.1f} MB · 目录 <code>{_escape(str(self._songs_dir))}</code></p>
  {banner}
  <div class="card">
    <form method="post" enctype="multipart/form-data">
      <input type="file" name="files" multiple accept="{accept}">
      <button type="submit">上传到曲库</button>
      <span class="sub">支持 {accept}</span>
    </form>
  </div>
  <div class="card">
    <table>
      <thead><tr><th>歌名</th><th>文件</th><th>大小</th><th>修改时间</th></tr></thead>
      <tbody>{table}</tbody>
    </table>
  </div>
  <p class="sub">同名文件会保留原曲，请改名后再上传。也可以直接把音频文件复制到上面的目录，再刷新页面。</p>
</body>
</html>"""

    @staticmethod
    def _as_bool(value) -> bool:
        if isinstance(value, str):
            return value.strip().lower() not in {"false", "0", "no", "off"}
        return bool(value)

    @staticmethod
    def _as_float(value, default: float, minimum: float, maximum: float) -> float:
        try:
            number = float(value)
        except (TypeError, ValueError):
            number = default
        return min(maximum, max(minimum, number))

    @staticmethod
    def _find_ffmpeg() -> str | None:
        try:
            path = imageio_ffmpeg.get_ffmpeg_exe()
        except Exception:  # noqa: BLE001 - fall back to the WAV file
            return None
        return path if Path(path).is_file() else None

    def _songs(self) -> list[Path]:
        try:
            songs = [
                path
                for path in self._songs_dir.iterdir()
                if path.is_file() and path.suffix.lower() in _SUPPORTED_SUFFIXES
            ]
        except OSError as exc:
            raise SingError(
                "Could not read the song directory",
                public_message="读取歌曲目录失败，请检查曲库设置",
            ) from exc
        return sorted(songs, key=lambda item: item.name.casefold())

    def _pick_song(self, session: str, songs: list[Path]) -> Path:
        if not songs:
            raise SingError(
                "Empty song library", public_message="歌曲目录里没有可用的音频文件"
            )
        last = self._last_song.get(session)
        if self.avoid_repeat and len(songs) > 1:
            candidates = [song for song in songs if song.name != last] or songs
        else:
            candidates = songs
        return random.choice(candidates)

    def _available_titles(self, songs: list[Path]) -> str:
        return "、".join(_title_of(song) for song in songs)

    @staticmethod
    def _build_aliases(configured) -> dict[str, str]:
        """内置中文叫法 + 配置里的追加项；配置项优先。"""
        aliases = dict(_BUILTIN_ALIASES)
        if isinstance(configured, dict):
            aliases.update(
                {
                    str(key): str(value)
                    for key, value in configured.items()
                    if key and value
                }
            )
        return aliases

    def _miss_message(self, request: str, songs: list[Path]) -> str:
        title = request or "这首"
        if self.miss_reply:
            catalog = self._available_titles(songs)
            return self.miss_reply.replace("{title}", title).replace("{songs}", catalog)
        return random.choice(_MISS_LINES).replace("{title}", title)

    async def _safe_send(self, event: AstrMessageEvent, text: str) -> None:
        try:
            await event.send(event.plain_result(text))
        except Exception as exc:  # noqa: BLE001 - progress messages are best effort
            logger.debug("[LocalSing] 发送进度消息失败: %s", exc)

    def _cache_path(self, song: Path) -> Path:
        # Preserve the source identity across libraries, content changes and bitrate changes.
        source = song.stat()
        identity = (
            f"{song.resolve()}\0{source.st_size}\0{source.st_mtime_ns}\0{self.bitrate}"
        )
        digest = hashlib.sha256(identity.encode("utf-8")).hexdigest()[:24]
        safe_stem = _UNSAFE_FILENAME.sub("_", song.stem)[:64]
        return self._cache_dir / f"{safe_stem}_{self.bitrate}_{digest}.mp3"

    def _prune_cache(self, protected: set[Path]) -> bool:
        """Remove stale plugin-generated MP3s, then evict the oldest files over quota.

        Args:
            protected: Cache paths currently being prepared for delivery or sent.

        Returns:
            Whether an in-use file or a failed deletion left cleanup pending.
        """
        try:
            root = self._cache_dir.resolve()
            if root != self._cache_dir or root == self._songs_dir.resolve():
                return False
            files = list(self._cache_dir.iterdir())
        except (OSError, RuntimeError):
            return False

        entries = []
        for path in files:
            if not _CACHE_FILENAME.fullmatch(path.name):
                continue
            try:
                info = path.stat(follow_symlinks=False)
            except OSError:
                continue
            if stat.S_ISREG(info.st_mode):
                entries.append((info.st_mtime_ns, info.st_size, path))
        if not entries:
            return False

        try:
            current = {
                self._cache_path(song)
                for song in self._songs()
                if song.suffix.lower() != ".mp3"
            }
        except (SingError, OSError, RuntimeError):
            # An interrupted catalog scan cannot prove any file is an orphan.
            current = None

        size = sum(item[1] for item in entries)
        pending = False

        def evict(path: Path, size_bytes: int) -> None:
            nonlocal size, pending
            if path in protected:
                pending = True
                return
            try:
                path.unlink(missing_ok=True)
            except OSError:
                pending = True
                logger.debug("[LocalSing] Could not evict a cached MP3", exc_info=True)
            else:
                size -= size_bytes

        live = []
        for entry in entries:
            _, size_bytes, path = entry
            if not size_bytes or (current is not None and path not in current):
                evict(path, size_bytes)
            else:
                live.append(entry)
        for _, size_bytes, path in sorted(live):
            if size <= self._cache_limit:
                break
            evict(path, size_bytes)
        return pending

    async def _to_mp3(self, song: Path) -> Path:
        """Convert a song to a cached MP3, returning the original MP3 if any."""

        if song.suffix.lower() == ".mp3":
            return song
        if not self._ffmpeg:
            raise SingError(
                "ffmpeg unavailable",
                public_message="没有找到 ffmpeg，暂时无法转码，请检查插件的 ffmpeg 安装",
            )

        async with self._convert_lock:
            if await _file_io(self._cache_dir.resolve) != self._cache_dir:
                raise SingError("Cache path redirected")
            output = await _file_io(self._cache_path, song)
            try:
                info = await _file_io(output.stat, follow_symlinks=False)
            except OSError:
                pass
            else:
                if stat.S_ISREG(info.st_mode) and info.st_size > 0:
                    try:
                        await _file_io(os.utime, output, None)
                    except OSError:
                        logger.debug(
                            "[LocalSing] Could not refresh cached MP3 timestamp",
                            exc_info=True,
                        )
                    return output

            attempt = uuid4().hex
            part = output.with_name(f"{output.name}.{attempt}.part")
            log_path = output.with_name(f"{output.name}.{attempt}.ffmpeg.log")
            command = [
                self._ffmpeg,
                "-hide_banner",
                "-loglevel",
                "error",
                "-nostdin",
                "-y",
                "-i",
                str(song),
                "-vn",
                "-codec:a",
                "libmp3lame",
                "-b:a",
                self.bitrate,
                "-map_metadata",
                "-1",
                "-id3v2_version",
                "3",
                "-f",
                "mp3",
                str(part),
            ]
            try:
                with log_path.open("wb") as log_file:
                    try:
                        process = await asyncio.create_subprocess_exec(
                            *command,
                            stdout=asyncio.subprocess.DEVNULL,
                            stderr=log_file,
                        )
                    except OSError as exc:
                        raise SingError("Could not start ffmpeg") from exc

                    try:
                        await asyncio.wait_for(process.wait(), timeout=180)
                    except (TimeoutError, asyncio.CancelledError) as exc:
                        if process.returncode is None:
                            try:
                                process.kill()
                            except OSError:
                                pass
                        await process.wait()
                        if isinstance(exc, TimeoutError):
                            raise SingError(
                                "ffmpeg timed out",
                                public_message="歌曲转码超时了，稍后再试吧",
                            ) from exc
                        raise

                if process.returncode != 0:
                    try:
                        detail = (
                            await _file_io(
                                log_path.read_text, encoding="utf-8", errors="replace"
                            )
                        ).strip()
                    except OSError:
                        detail = ""
                    raise SingError(
                        f"ffmpeg exited with {process.returncode}: {detail[-300:]}"
                    )
                if (await _file_io(part.stat)).st_size <= 0:
                    raise SingError("ffmpeg did not produce a usable MP3")
                await _file_io(part.replace, output)
            finally:
                # Windows requires both the child process and this log handle to
                # be closed before deleting temporary files, including on cancel.
                for temporary in (part, log_path):
                    try:
                        await _file_io(temporary.unlink, missing_ok=True)
                    except OSError:
                        logger.debug(
                            "[LocalSing] Could not remove a conversion file",
                            exc_info=True,
                        )
            self._cache_prune_pending = await _file_io(
                self._prune_cache, {*self._cache_in_use, output}
            )
            return output

    async def _serve(
        self,
        event: AstrMessageEvent,
        requested: str = "",
        *,
        songs: list[Path] | None = None,
        matched: tuple[Path, float] | None = None,
    ) -> AsyncIterator[MessageEventResult]:
        if not self.enabled:
            yield event.plain_result("唱歌功能暂时关闭了。")
            return

        session = event.unified_msg_origin
        now = time.monotonic()
        last_time = self._last_time.get(session)
        if self.cooldown_seconds > 0 and last_time is not None:
            wait = self.cooldown_seconds - (now - last_time)
            if wait > 0:
                yield event.plain_result(f"刚唱过啦，{wait:.0f} 秒后再来吧。")
                return
        if session in self._inflight_sessions:
            yield event.plain_result("正在准备上一首歌，请稍等")
            return

        self._inflight_sessions.add(session)
        protected: Path | None = None
        try:
            try:
                if songs is None:
                    songs = await asyncio.to_thread(self._songs)
                    if requested:
                        matched = _match_song(requested, songs, self.aliases)
                if requested:
                    if matched is None:
                        yield event.plain_result(self._miss_message(requested, songs))
                        return
                    song, score = matched
                    logger.debug(
                        "[LocalSing] Song request %r matched %s (%.2f)",
                        requested,
                        song.name,
                        score,
                    )
                else:
                    song = self._pick_song(session, songs)
                title = _title_of(song)
                await self._safe_send(event, f"🎤 正在准备：{title}…")
                audio = await self._to_mp3(song)
                if audio != song and audio.parent == self._cache_dir:
                    # Keep the attachment present through AstrBot's send, including on concurrent plays.
                    self._cache_in_use[audio] += 1
                    protected = audio
                size_mb = (await asyncio.to_thread(audio.stat)).st_size / 1024**2
                summary = (
                    (f"🎤 就这首：{title}\n" if requested else "🎤 随机唱一首\n")
                    + f"🎵 {title}\n"
                    + f"📦 MP3 · {self.bitrate} · {size_mb:.1f} MB"
                )
                if self.send_mode == "record":
                    component = Comp.Record.fromFileSystem(path=str(audio))
                else:
                    component = Comp.File(name=f"{title}.mp3", file=str(audio))

                result = event.chain_result([Comp.Plain(summary), component])
                result.use_t2i(False)
            except Exception as exc:
                logger.exception("[LocalSing] Could not prepare a song for delivery")
                message = (
                    exc.public_message
                    if isinstance(exc, SingError)
                    else _PREPARATION_FAILED
                )
                yield event.plain_result(f"❌ {message}")
                return

            self._last_song[session] = song.name
            self._last_time[session] = time.monotonic()
            for recent in (self._last_song, self._last_time):
                recent.move_to_end(session)
                if len(recent) > _MAX_TRACKED_SESSIONS:
                    recent.popitem(last=False)
            yield result
        finally:
            self._inflight_sessions.discard(session)
            if protected is not None:
                self._cache_in_use[protected] -= 1
                if not self._cache_in_use[protected]:
                    del self._cache_in_use[protected]
                    if self._cache_prune_pending:
                        async with self._convert_lock:
                            self._cache_prune_pending = await _file_io(
                                self._prune_cache, set(self._cache_in_use)
                            )

    @filter.command("唱歌", alias={"唱一首", "sing", "来首歌"}, priority=101)
    async def sing_command(self, event: AstrMessageEvent):
        """唱歌；带上歌名就是点歌，例如“/唱歌 Desire”。"""

        text = (event.get_message_str() or "").strip()
        raw = (getattr(event.message_obj, "message_str", "") or "").strip()
        # AstrBot removes the wake prefix before matching commands. In a private
        # chat it also matches bare command names, which use the request parser.
        if event.is_stopped() or (
            text == raw and not event.get_extra("_consumed_wake_prefix")
        ):
            return
        title = _strip_title_quotes(_strip_command(text))
        try:
            async with aclosing(self._serve(event, title)) as results:
                async for result in results:
                    yield result
        finally:
            event.stop_event()

    @filter.custom_filter(_AddressedFilter, priority=-20)
    async def sing_natural_language(self, event: AstrMessageEvent):
        """自然语言点歌，例如“唱首 Desire”“来首好听的”。"""

        if event.get_extra("_consumed_wake_prefix"):
            return
        if not self.enabled or event.is_stopped():
            return
        text = (event.get_message_str() or "").strip()
        raw = (getattr(event.message_obj, "message_str", "") or "").lstrip()
        if (
            not text
            or text.startswith(("/", "／", "!", "！"))
            or raw.startswith(("/", "／", "!", "！"))
        ):
            return
        if not (event.is_private_chat() or event.is_at_or_wake_command):
            return

        try:
            songs = await asyncio.to_thread(self._songs)
        except SingError:
            return
        request = _parse_sing_request(text, songs, self.aliases)
        if request is None:
            return

        requested, matched = request
        # Yield the result before stopping the event, so the respond stage can
        # still deliver the audio/file component.
        try:
            async with aclosing(
                self._serve(event, requested, songs=songs, matched=matched)
            ) as results:
                async for result in results:
                    yield result
        finally:
            event.stop_event()
