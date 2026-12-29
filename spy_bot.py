"""
Бот для Telegram Business (режим "Автоматизация чатов").
Присылает владельцу:
  - исходный текст, если собеседник отредактировал сообщение
  - копию сообщения (включая медиа), если собеседник его удалил
Обычные фото/видео/голосовые/кружки сразу не пересылаются — только
сохраняются на случай последующего редактирования или удаления.
Если в любом сообщении боту есть ссылка на Instagram, TikTok, YouTube,
YouTube Shorts, Pinterest, Threads, Twitter/X или VK, бот скачивает и
присылает медиа.
Если в личном сообщении боту есть ссылка, но она не поддерживается,
бот присылает список поддерживаемых платформ.

Команды:
  /help             — список всех команд (доступна всем)

Команды только для владельца (того, кто подключил бота через
"Телеграм для бизнеса"):
  /contacts         — список собеседников, от которых есть сохранённые
                      сообщения, с их ID чата
  /history <ID>     — присылает весь сохранённый текст и медиа из
                      указанного чата прямо в переписку с ботом
  /search <слово>   — поиск по всей сохранённой истории сразу во всех чатах
  /stats [ID]       — статистика по собеседникам: сколько сообщений,
                      правок и удалений. Без ID — по всем чатам сразу,
                      с ID — только по одному чату (ID из /contacts)
  Текстовый запрос  — ищет композиции в доступных музыкальных источниках.\n  /mp3 <ссылка>     — скачивает музыку (YouTube, YouTube Music,
                      SoundCloud, Spotify) и присылает как аудио.
                      Для Spotify ищет тот же трек на YouTube по
                      названию, так как сам Spotify защищён от скачивания.
                      Требует ffmpeg: pkg install ffmpeg

Установка:  pip install "aiogram>=3.7" "yt-dlp>=2024.1.1"
Запуск:     BOT_TOKEN=123:ABC python spy_bot.py
"""
import asyncio
import html
import hashlib
import hmac
import logging
import csv
import difflib
import os
import re
import shutil
import subprocess
import sqlite3
import tempfile
import io
import json
import time
import xml.etree.ElementTree as ET
from zoneinfo import ZoneInfo
import secrets
import urllib.parse

import aiohttp
from aiohttp import web
from aiogram import Bot, Dispatcher, F
from aiogram.client.session.aiohttp import AiohttpSession
from aiogram.client.telegram import TelegramAPIServer
from aiogram.dispatcher.middlewares.base import BaseMiddleware
from aiogram.exceptions import TelegramBadRequest
from aiogram.filters import Command, CommandStart
from aiogram.types import (
    BusinessConnection,
    BusinessMessagesDeleted,
    CallbackQuery,
    FSInputFile,
    ForceReply,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
    MenuButtonWebApp,
    WebAppInfo,
)
from yt_dlp import YoutubeDL

ANSI_RE = re.compile(r"\x1b\[[0-9;]*m")


# Cookies читаются только из локального файла или заданного пути.
# Секреты не хранятся в GitHub и не выводятся в логи.
COOKIE_FILE = os.getenv("YTDLP_COOKIE_FILE", "m.youtube.com_cookies.txt")
COOKIE_CANDIDATES = (
    COOKIE_FILE,
    "/data/m.youtube.com_cookies.txt",
    "/data/cookies.txt",
    "cookies.txt",
)

def check_local_cookie_file(path: str | None = None) -> tuple[bool, int]:
    """Проверяет наличие и структуру Netscape-файла, не раскрывая его значения."""
    candidates = (path,) if path else COOKIE_CANDIDATES
    for candidate in candidates:
        if not candidate or not os.path.isfile(candidate):
            continue
        valid_rows = 0
        try:
            with open(candidate, "r", encoding="utf-8", errors="replace") as cookie_file:
                for raw_line in cookie_file:
                    line = raw_line.strip()
                    if not line or line.startswith("#"):
                        continue
                    if len(line.split("\t")) == 7:
                        valid_rows += 1
        except OSError:
            continue
        return True, valid_rows
    return False, 0


def _with_local_cookies(options: dict) -> dict:
    """Подключает первый найденный непустой локальный Netscape cookies-файл."""
    configured = dict(options)
    for candidate in COOKIE_CANDIDATES:
        if candidate and os.path.isfile(candidate) and os.path.getsize(candidate) > 0:
            configured["cookiefile"] = candidate
            break
    return configured


def _with_platform_cookies(options: dict, url: str) -> dict:
    """Выбирает отдельный cookies-файл Instagram; для остальных платформ сохраняет прежнюю логику."""
    configured = dict(options)
    if INSTAGRAM_RE.search(url):
        candidates = (
            os.getenv("INSTAGRAM_COOKIE_FILE", "/data/instagram_cookies.txt"),
            "/data/instagram_cookies.txt",
            "/app/instagram_cookies.txt",
            "/app/cookies.txt",
            "cookies.txt",
        )
        for candidate in candidates:
            if candidate and os.path.isfile(candidate) and os.path.getsize(candidate) > 0:
                configured["cookiefile"] = candidate
                break
        return configured
    return _with_local_cookies(configured)


def clean_error(e: Exception) -> str:
    """Убирает ANSI-коды цвета и обрезает длинный текст ошибки yt-dlp."""
    text = ANSI_RE.sub("", str(e)).strip()
    return text if len(text) <= 300 else text[:300] + "…"


def friendly_download_error(e: Exception, url: str) -> str:
    """Возвращает понятную причину сбоя, не раскрывая cookies и другие секреты."""
    raw = str(e).lower()
    if INSTAGRAM_RE.search(url) and any(
        marker in raw for marker in (
            "content is unreachable", "login required", "cookies",
            "authentication", "private", "not available",
        )
    ):
        return (
            "Instagram не предоставил доступ к этой публикации. "
            "Проверьте авторизацию cookies и доступность публикации "
            "(Story может быть доступна только подписчикам или владельцу)."
        )
    return "Не удалось скачать медиа. Попробуйте позже или проверьте ссылку."


INSTAGRAM_RE = re.compile(
    r"https?://(?:www\.)?instagram\.com/\S+", re.IGNORECASE
)
TIKTOK_RE = re.compile(
    r"https?://(?:www\.|vm\.|vt\.)?tiktok\.com/\S+", re.IGNORECASE
)
YOUTUBE_RE = re.compile(
    r"https?://(?:(?:www|m)\\.)?youtube\\.com/(?:watch\\?[^\\s]*v=|shorts/|live/|embed/|v/)[^\\s&]+"
    r"|https?://youtu\\.be/[^\\s?]+",
    re.IGNORECASE,
)
PINTEREST_RE = re.compile(
    r"https?://(?:www\.|[a-z]{2}\.)?pinterest\.\w+/\S+|https?://pin\.it/\S+",
    re.IGNORECASE,
)
THREADS_RE = re.compile(
    r"https?://(?:www\.)?threads\.(?:net|com)/\S+", re.IGNORECASE
)
TWITTER_RE = re.compile(
    r"https?://(?:www\.|mobile\.)?(?:twitter|x)\.com/\S+", re.IGNORECASE
)
VK_RE = re.compile(
    r"https?://(?:www\.|m\.)?(?:vk\.com|vkvideo\.ru)/\S+", re.IGNORECASE
)
# Любая из поддерживаемых ссылок, в порядке проверки
SOCIAL_RE = re.compile(
    "|".join(
        p.pattern
        for p in (
            INSTAGRAM_RE, TIKTOK_RE, YOUTUBE_RE, PINTEREST_RE, THREADS_RE,
            TWITTER_RE, VK_RE,
        )
    ),
    re.IGNORECASE,
)
# Любая ссылка вообще — чтобы отличить "неподдерживаемую" от "не ссылка"
ANY_LINK_RE = re.compile(r"https?://\S+", re.IGNORECASE)

# --- Музыка (команда /mp3) ---
YTMUSIC_RE = re.compile(r"https?://music\.youtube\.com/\S+", re.IGNORECASE)
SOUNDCLOUD_RE = re.compile(
    r"https?://(?:www\.|m\.|on\.)?soundcloud\.com/\S+", re.IGNORECASE
)
SPOTIFY_RE = re.compile(r"https?://open\.spotify\.com/\S+", re.IGNORECASE)
# Ссылки, которые yt-dlp может скачать как аудио напрямую (без поиска по названию)
DIRECT_AUDIO_RE = re.compile(
    "|".join(p.pattern for p in (YOUTUBE_RE, YTMUSIC_RE, SOUNDCLOUD_RE)),
    re.IGNORECASE,
)

# Собственный лимит размера скачивания отключён.
YOUTUBE_FORMAT = "bv*[ext=mp4]+ba[ext=m4a]/b[ext=mp4]/bv*+ba/b"
PENDING_DOWNLOADS = {}  # временные запросы выбора качества в личном чате
PENDING_DB_IMPORTS = set()  # владельцы, ожидающие загрузку резервной SQLite-базы


def _extract_meta(info: dict) -> dict:
    """Достаёт ник автора и описание из info-словаря yt-dlp."""
    return {
        "author": info.get("uploader") or info.get("channel") or info.get("uploader_id") or "",
        "description": (info.get("description") or "").strip(),
    }


async def download_media(url: str, quality_height: int | None = None) -> tuple[list[str], dict]:
    """Скачивает медиа по ссылке (Instagram/TikTok/YouTube и др.).

    Возвращает (пути_к_файлам, метаданные), где метаданные — это
    {"author": ник автора, "description": описание/подпись}.
    """
    tmp_dir = tempfile.mkdtemp(prefix="media_")
    opts = {
        "outtmpl": os.path.join(tmp_dir, "%(id)s.%(ext)s"),
        "quiet": True,
        "no_warnings": True,
        "noplaylist": True,
        "socket_timeout": 30,
        "retries": 5,
        "fragment_retries": 5,
        "extractor_retries": 3,
        "file_access_retries": 3,
        "http_chunk_size": 10 * 1024 * 1024,
        "concurrent_fragment_downloads": 2,
        "sleep_interval_requests": 1,
    }
    if YOUTUBE_RE.search(url):
        # TV player client помогает получать публичные форматы без API-ключа.
        opts["extractor_args"] = {"youtube": {"player_client": ["tv"]}}
        # По умолчанию берём лучшее доступное качество без искусственного лимита 720p.
        # Если пользователь явно выбрал качество, учитываем его без дополнительного потолка.
        if quality_height:
            quality_height = max(1, int(quality_height))
            # Respect the user's selected maximum height in every fallback.
            # Prefer MP4/M4A, then any source format within the selected limit.
            opts["format"] = (
                f"bv*[height<={quality_height}][ext=mp4]+ba[ext=m4a]/"
                f"b[height<={quality_height}][ext=mp4]/"
                f"bv*[height<={quality_height}]+ba/b[height<={quality_height}]"
            )
        else:
            opts["format"] = YOUTUBE_FORMAT
        opts["noplaylist"] = True
        opts["merge_output_format"] = "mp4"
    else:
        opts["noplaylist"] = False  # карусели Instagram скачиваются целиком

    loop = asyncio.get_event_loop()

    def _run():
        last_error = None
        # Несколько попыток с разными форматами повышают шанс скачать ролик,
        # если источник не отдаёт выбранное качество или отдельную дорожку.
        format_candidates = [opts.get("format")] if opts.get("format") else [None]
        if YOUTUBE_RE.search(url):
            if quality_height:
                format_candidates = [
                    f"bv*[height<={quality_height}][ext=mp4]+ba[ext=m4a]/b[height<={quality_height}][ext=mp4]/bv*[height<={quality_height}]+ba/b[height<={quality_height}]",
                    f"b[height<={quality_height}]",
                ]
            else:
                format_candidates = [
                    "bv*[ext=mp4]+ba[ext=m4a]/b[ext=mp4]/bv*+ba/b",
                    "b",
                ]
        is_instagram = bool(INSTAGRAM_RE.search(url))
        for attempt, fmt in enumerate(format_candidates, start=1):
            attempt_opts = dict(opts)
            if fmt:
                attempt_opts["format"] = fmt

            # Только Instagram: сначала пробуем публичную загрузку без cookies,
            # затем повторяем с отдельным Instagram cookies-файлом.
            if is_instagram:
                # Instagram возвращаем к прежнему прямому вызову yt-dlp без cookies.
                cookie_attempts = [("Instagram legacy direct download", dict(attempt_opts))]
            else:
                cookie_attempts = [("existing cookie handling", _with_platform_cookies(attempt_opts, url))]

            for cookie_label, download_opts in cookie_attempts:
                try:
                    with YoutubeDL(download_opts) as ydl:
                        info = ydl.extract_info(url, download=True)
                        entries = [e for e in info.get("entries", []) if e] if info.get("entries") else [info]
                        files = []
                        for entry in entries:
                            # filepath учитывает фактическое имя после post-processing.
                            candidate = entry.get("filepath") or ydl.prepare_filename(entry)
                            if not os.path.isfile(candidate):
                                requested = entry.get("requested_downloads") or []
                                candidate = next((x.get("filepath") for x in requested
                                                  if x.get("filepath") and os.path.isfile(x["filepath"])),
                                                 candidate)
                            if os.path.isfile(candidate) and os.path.getsize(candidate) > 0:
                                if is_instagram:
                                    # Отсекаем крошечные ошибочные файлы, которые Telegram показывает как 0:00.
                                    size = os.path.getsize(candidate)
                                    if size < 1024:
                                        raise ValueError(f"Instagram вернул неполный файл ({size} байт)")
                                    if candidate.lower().endswith(VIDEO_EXTS):
                                        probe = subprocess.run(
                                            ["ffprobe", "-v", "error", "-select_streams", "v:0",
                                             "-show_entries", "stream=codec_name", "-of",
                                             "default=noprint_wrappers=1:nokey=1", candidate],
                                            check=True, capture_output=True, text=True, timeout=30,
                                        )
                                        if not probe.stdout.strip():
                                            raise ValueError("Instagram-файл не содержит видеопоток")
                                files.append(candidate)
                        if not files:
                            raise FileNotFoundError("yt-dlp завершился без готового файла")
                        meta = _extract_meta(entries[0])
                        if not meta["author"]:
                            meta["author"] = info.get("uploader") or info.get("uploader_id") or ""
                        return files, meta
                except Exception as exc:
                    last_error = exc
                    logging.warning("Download attempt %s/%s (%s; %s) failed: %s",
                                    attempt, len(format_candidates), cookie_label, fmt or "default",
                                    clean_error(exc))
                    # Для Instagram после публичной ошибки пробуем авторизованный вариант.
                    if not is_instagram:
                        break
        raise last_error

    global ACTIVE_DOWNLOADS
    ACTIVE_DOWNLOADS += 1
    try:
        files, meta = await loop.run_in_executor(None, _run)
        return files, meta
    except Exception:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        raise
    finally:
        ACTIVE_DOWNLOADS = max(0, ACTIVE_DOWNLOADS - 1)


async def available_youtube_qualities(url: str) -> list[int]:
    """Возвращает реально доступные высоты YouTube-видео без скачивания."""
    loop = asyncio.get_running_loop()
    def _probe():
        opts = {
            "quiet": True, "no_warnings": True, "noplaylist": True,
            "skip_download": True,
            "extractor_args": {"youtube": {"player_client": ["tv"]}},
        }
        with YoutubeDL(_with_local_cookies(opts)) as ydl:
            info = ydl.extract_info(url, download=False)
        heights = {int(f["height"]) for f in info.get("formats", [])
                   if f.get("height") and f.get("vcodec") != "none"}
        return sorted(heights, reverse=True)
    return await loop.run_in_executor(None, _probe)


def quality_keyboard(key: str, heights: list[int]) -> InlineKeyboardMarkup:
    rows = []
    for i in range(0, len(heights), 2):
        pair = heights[i:i+2]
        rows.append([InlineKeyboardButton(
            text=f"{h}p" + (" HD" if h >= 720 else ""),
            callback_data=f"dlq:{key}:v:{h}") for h in pair])
    rows.append([InlineKeyboardButton(text="🎵 Только аудио (MP3)", callback_data=f"dlq:{key}:a:0")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


async def spotify_track_title(url: str) -> str:
    """Достаёт название трека и исполнителя со страницы Spotify через
    публичный oEmbed-эндпоинт (без входа в аккаунт, только по ссылке).
    Spotify сам защищён и не отдаёт аудио — поэтому дальше мы ищем
    тот же трек на YouTube по этому названию.
    """
    oembed_url = f"https://open.spotify.com/oembed?url={url}"
    async with aiohttp.ClientSession() as session:
        async with session.get(oembed_url, timeout=aiohttp.ClientTimeout(total=15)) as resp:
            resp.raise_for_status()
            data = await resp.json()
    return data.get("title", "")


async def download_audio(query_or_url: str) -> tuple[str, dict]:
    """Скачивает аудио (YouTube/YouTube Music/SoundCloud, либо поисковый
    запрос вида 'ytsearch1:название трека' — для случая Spotify).
    Возвращает (путь_к_mp3, {"title": ..., "author": ...}).
    Требует установленный ffmpeg (pkg install ffmpeg), иначе конвертация
    в mp3 не сработает.
    """
    tmp_dir = tempfile.mkdtemp(prefix="audio_")
    opts = {
        "outtmpl": os.path.join(tmp_dir, "%(id)s.%(ext)s"),
        "quiet": True,
        "no_warnings": True,
        "noplaylist": True,
        "socket_timeout": 30,
        "retries": 5,
        "fragment_retries": 5,
        "extractor_retries": 3,
        "file_access_retries": 3,
        "sleep_interval_requests": 1,
        "format": "bestaudio/best",
        "extractor_args": {"youtube": {"player_client": ["tv"]}},
        "postprocessors": [{
            "key": "FFmpegExtractAudio",
            "preferredcodec": "mp3",
            "preferredquality": "192",
        }],
    }
    loop = asyncio.get_event_loop()

    def _run():
        last_error = None
        for attempt in range(1, 4):
            try:
                with YoutubeDL(_with_local_cookies(opts)) as ydl:
                    info = ydl.extract_info(query_or_url, download=True)
                    if "entries" in info:
                        info = next((entry for entry in info["entries"] if entry), None)
                    if not info:
                        raise ValueError("Источник не вернул аудиофайл")
                    base = info.get("filepath") or ydl.prepare_filename(info)
                    mp3_path = os.path.splitext(base)[0] + ".mp3"
                    if not os.path.isfile(mp3_path) or os.path.getsize(mp3_path) == 0:
                        # Некоторые источники сохраняют исходное расширение после обработки.
                        candidates = [p for p in os.listdir(tmp_dir)
                                      if p.lower().endswith(".mp3")]
                        if candidates:
                            mp3_path = os.path.join(tmp_dir, candidates[0])
                    if not os.path.isfile(mp3_path) or os.path.getsize(mp3_path) == 0:
                        raise FileNotFoundError("MP3 не создан после конвертации")
                    meta = {
                        "title": info.get("title") or "",
                        "author": info.get("uploader") or info.get("artist") or info.get("channel") or "",
                    }
                    return mp3_path, meta
            except Exception as exc:
                last_error = exc
                if attempt < 3:
                    logging.warning("Audio attempt %s/3 failed: %s", attempt, clean_error(exc))
        raise last_error

    global ACTIVE_DOWNLOADS
    ACTIVE_DOWNLOADS += 1
    try:
        return await loop.run_in_executor(None, _run)
    except Exception:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        raise
    finally:
        ACTIVE_DOWNLOADS = max(0, ACTIVE_DOWNLOADS - 1)


ACTIVE_DOWNLOADS = 0
STARTED_AT = time.monotonic()
ALERT_COOLDOWN = {}

TOKEN = os.environ["BOT_TOKEN"]
# Если задан OWNER_ID — /contacts и /history работают строго для этого
# Telegram ID, даже если бота подключат с другого аккаунта. Если не задан —
# работает прежняя проверка (любой, кто подключил бота через business-режим).
OWNER_ID = int(os.environ["OWNER_ID"]) if os.environ.get("OWNER_ID") else None
GAMES_TEST_URL = os.getenv("GAMES_TEST_URL", "").strip()
LOCAL_API_URL = os.getenv("TELEGRAM_LOCAL_API_URL")
if LOCAL_API_URL:
    local_api = TelegramAPIServer.from_base(LOCAL_API_URL, is_local=True)
    bot = Bot(TOKEN, session=AiohttpSession(api=local_api))
else:
    bot = Bot(TOKEN)
dp = Dispatcher()

# Railway Volume: use persistent /data when mounted; local fallback otherwise.
DB_DIR = "/data" if os.path.isdir("/data") and os.access("/data", os.W_OK) else os.getcwd()
DB_PATH = os.path.join(DB_DIR, "messages.db")
db = sqlite3.connect(DB_PATH, timeout=5.0)
# Better SQLite responsiveness under concurrent bot handlers and durable WAL writes.
db.execute("PRAGMA journal_mode=WAL")
db.execute("PRAGMA synchronous=NORMAL")
db.execute("PRAGMA busy_timeout=5000")
db.execute("PRAGMA temp_store=MEMORY")
db.execute("PRAGMA cache_size=-16000")
db.execute(
    """CREATE TABLE IF NOT EXISTS msgs (
        conn_id TEXT, chat_id INTEGER, msg_id INTEGER,
        sender TEXT, text TEXT, mtype TEXT, file_id TEXT,
        PRIMARY KEY (conn_id, chat_id, msg_id))"""
)
db.execute(
    "CREATE TABLE IF NOT EXISTS owners (conn_id TEXT PRIMARY KEY, owner_id INTEGER, owner_chat INTEGER)"
)
db.execute(
    "CREATE TABLE IF NOT EXISTS users (chat_id INTEGER PRIMARY KEY, lang TEXT)"
)
db.execute("""CREATE TABLE IF NOT EXISTS user_consents (
    user_id INTEGER PRIMARY KEY, language TEXT NOT NULL,
    accepted_version TEXT NOT NULL, accepted_at INTEGER NOT NULL
)""")
db.commit()
db.execute(
    """CREATE TABLE IF NOT EXISTS events (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        conn_id TEXT, chat_id INTEGER, sender TEXT, event_type TEXT, ts INTEGER
    )"""
)

db.execute("CREATE TABLE IF NOT EXISTS bot_settings (owner_id INTEGER, key TEXT, value TEXT, PRIMARY KEY(owner_id,key))")
# Дополнительная CRM, аналитика и аудит.
db.execute("""CREATE TABLE IF NOT EXISTS admin_audit (
    id INTEGER PRIMARY KEY AUTOINCREMENT, admin_id INTEGER, action TEXT,
    target_id INTEGER, details TEXT, ts INTEGER
)""")
db.execute("""CREATE TABLE IF NOT EXISTS bot_admins (
    user_id INTEGER PRIMARY KEY, added_by INTEGER NOT NULL, created_at INTEGER NOT NULL
)""")
_admin_columns = {row[1] for row in db.execute("PRAGMA table_info(bot_admins)").fetchall()}
if "created_at" not in _admin_columns:
    db.execute("ALTER TABLE bot_admins ADD COLUMN created_at INTEGER NOT NULL DEFAULT 0")
    db.commit()
db.execute("""CREATE TABLE IF NOT EXISTS admin_permissions (
    user_id INTEGER NOT NULL, permission TEXT NOT NULL, enabled INTEGER NOT NULL DEFAULT 1,
    PRIMARY KEY (user_id, permission)
)""")
ADMIN_PERMISSION_LABELS = [
    ("analytics", "📊 Аналитика"),
    ("audit", "🧾 Журнал"),
    ("blacklist", "🚫 Чёрный список"),
    ("broadcast", "📣 Рассылка"),
    ("export", "📤 Экспорт"),
    ("features", "🧩 Функции"),
    ("history", "📁 История"),
    ("limits", "🎚 Лимиты"),
    ("panel", "🛠 Панель"),
    ("search", "🔎 Поиск"),
    ("server", "🖥 Сервер"),
    ("settings", "⚙️ Настройки"),
    ("storage", "💾 Хранилище"),
    ("subscriptions", "💎 Подписки"),
    ("users", "👥 Пользователи"),
    ("youtube_quality", "🎞 Качество YouTube"),
    ("antispam", "🛡 Антиспам"),
]
db.commit()
db.execute("""CREATE TABLE IF NOT EXISTS service_stats (
    service TEXT PRIMARY KEY, requests INTEGER NOT NULL DEFAULT 0,
    successes INTEGER NOT NULL DEFAULT 0, failures INTEGER NOT NULL DEFAULT 0
)""")
db.execute("""CREATE TABLE IF NOT EXISTS bot_errors (
    id INTEGER PRIMARY KEY AUTOINCREMENT, source TEXT, details TEXT, ts INTEGER
)""")
# Добавляем поля к существующим таблицам без потери старой базы.
def ensure_column(table, column, definition):
    cols = {r[1] for r in db.execute(f"PRAGMA table_info({table})")}
    if column not in cols:
        db.execute(f"ALTER TABLE {table} ADD COLUMN {column} {definition}")

# Миграция старой таблицы администраторов: существующие записи сохраняются.
ensure_column("bot_admins", "added_by", "INTEGER NOT NULL DEFAULT 0")
ensure_column("bot_admins", "created_at", "INTEGER NOT NULL DEFAULT 0")
db.commit()

# Индивидуальные права пользователей и дневные лимиты скачиваний.
db.execute("""CREATE TABLE IF NOT EXISTS user_limits (
    user_id INTEGER PRIMARY KEY,
    plan TEXT NOT NULL DEFAULT 'Unlimited',
    daily_limit INTEGER NOT NULL DEFAULT -1,
    blocked INTEGER NOT NULL DEFAULT 0,
    allow_mp3 INTEGER NOT NULL DEFAULT 1
)""")
db.execute("""CREATE TABLE IF NOT EXISTS user_usage (
    user_id INTEGER NOT NULL,
    day TEXT NOT NULL,
    downloads INTEGER NOT NULL DEFAULT 0,
    PRIMARY KEY(user_id, day)
)""")
db.execute("""CREATE TABLE IF NOT EXISTS user_profiles (
    user_id INTEGER PRIMARY KEY,
    first_name TEXT NOT NULL DEFAULT '',
    username TEXT NOT NULL DEFAULT '',
    registered_at INTEGER NOT NULL,
    started INTEGER NOT NULL DEFAULT 0
)""")
# Контакты из Telegram Business хранятся отдельно и никогда не считаются
# пользователями бота, пока сами не нажмут /start.
db.execute("""CREATE TABLE IF NOT EXISTS business_contacts (
    user_id INTEGER PRIMARY KEY,
    first_name TEXT NOT NULL DEFAULT '',
    username TEXT NOT NULL DEFAULT '',
    first_seen_at INTEGER NOT NULL DEFAULT 0,
    last_seen_at INTEGER NOT NULL DEFAULT 0,
    message_count INTEGER NOT NULL DEFAULT 0
)""")
# Migration: replace the previous default Free/5 with Unlimited/-1.
db.execute(
    "UPDATE user_limits SET plan='Unlimited', daily_limit=-1 "
    "WHERE plan='Free' AND daily_limit=5"
)
db.commit()

# Apply migrations only after the base tables have been created.
ensure_column("user_profiles", "last_active_at", "INTEGER NOT NULL DEFAULT 0")
ensure_column("user_profiles", "started", "INTEGER NOT NULL DEFAULT 0")
# Сохраняем в списке прежних пользователей тех, кто уже выбирал язык в личном чате.
# Это достоверный признак, что они запускали бота; Business-контакты сюда не попадут.
db.execute("UPDATE user_profiles SET started=1 WHERE user_id IN (SELECT chat_id FROM users)")
ensure_column("user_limits", "subscription_until", "INTEGER")
ensure_column("msgs", "sender_id", "INTEGER")
ensure_column("msgs", "sender_username", "TEXT NOT NULL DEFAULT ''")
ensure_column("msgs", "created_at", "INTEGER")
db.execute("""
    UPDATE msgs SET sender_username = COALESCE(
        (SELECT username FROM business_contacts
         WHERE business_contacts.user_id = msgs.sender_id), '')
    WHERE sender_username = '' AND sender_id IS NOT NULL
""")
db.execute("""
    INSERT OR IGNORE INTO business_contacts
        (user_id, first_name, username, first_seen_at, last_seen_at, message_count)
    SELECT COALESCE(sender_id, chat_id), MAX(sender), '', MIN(COALESCE(created_at, 0)),
           MAX(COALESCE(created_at, 0)), COUNT(*)
    FROM msgs
    WHERE COALESCE(sender_id, chat_id) IS NOT NULL
    GROUP BY COALESCE(sender_id, chat_id)
""")
db.commit()
db.execute("""CREATE TABLE IF NOT EXISTS download_history (
    id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER, service TEXT,
    created_at INTEGER NOT NULL, success INTEGER NOT NULL DEFAULT 1
)""")
# Index frequently filtered/sorted history and message tables.
db.execute("CREATE INDEX IF NOT EXISTS idx_msgs_created_at ON msgs(created_at)")
db.execute("CREATE INDEX IF NOT EXISTS idx_msgs_sender_id ON msgs(sender_id)")
db.execute("CREATE INDEX IF NOT EXISTS idx_msgs_chat_created ON msgs(chat_id, created_at)")
db.execute("CREATE INDEX IF NOT EXISTS idx_events_ts ON events(ts)")
db.execute("CREATE INDEX IF NOT EXISTS idx_events_conn_chat_ts ON events(conn_id, chat_id, ts)")
db.execute("CREATE INDEX IF NOT EXISTS idx_download_history_user_time ON download_history(user_id, created_at)")
db.execute("CREATE INDEX IF NOT EXISTS idx_user_profiles_active ON user_profiles(last_active_at)")
db.execute("CREATE INDEX IF NOT EXISTS idx_business_contacts_last_seen ON business_contacts(last_seen_at)")
# Новые концерты Москвы: храним ID уже известных событий, чтобы не рассылать повторы.
db.execute("""CREATE TABLE IF NOT EXISTS concerts_seen (
    event_id INTEGER PRIMARY KEY, title TEXT NOT NULL DEFAULT '', first_seen_at INTEGER NOT NULL
)""")
db.execute("""CREATE TABLE IF NOT EXISTS bot_runtime_state (
    key TEXT PRIMARY KEY, value TEXT NOT NULL
)""")
db.commit()

db.execute("""CREATE TABLE IF NOT EXISTS feature_usage (
    feature TEXT PRIMARY KEY, uses INTEGER NOT NULL DEFAULT 0,
    updated_at INTEGER NOT NULL
)""")
db.execute("""CREATE TABLE IF NOT EXISTS user_feature_usage (
    user_id INTEGER NOT NULL, feature TEXT NOT NULL,
    uses INTEGER NOT NULL DEFAULT 0, updated_at INTEGER NOT NULL,
    PRIMARY KEY (user_id, feature)
)""")
db.commit()



# Антиспам: максимум 8 сообщений за 10 секунд на пользователя.
_SPAM_WINDOW = 10
_SPAM_MAX = 8
_SPAM_BUCKETS = {}

class SpamProtectionMiddleware(BaseMiddleware):
    async def __call__(self, handler, event, data):
        user = getattr(event, "from_user", None)
        if setting("spam_protection", True) and user and not is_owner(user.id):
            now = time.monotonic()
            bucket = _SPAM_BUCKETS.setdefault(user.id, [])
            bucket[:] = [stamp for stamp in bucket if now - stamp < _SPAM_WINDOW]
            if len(bucket) >= _SPAM_MAX:
                try:
                    await event.answer("⏳ Слишком много запросов. Подождите немного.")
                except Exception:
                    pass
                return None
            bucket.append(now)
        return await handler(event, data)

dp.message.middleware(SpamProtectionMiddleware())

def audit_user_label(user_id: int | None) -> str:
    """Возвращает @username, имя и Telegram ID для журнала."""
    if not user_id:
        return "—"
    row = db.execute(
        """SELECT username, first_name FROM user_profiles WHERE user_id=?
           UNION ALL
           SELECT username, first_name FROM business_contacts WHERE user_id=?
           LIMIT 1""",
        (int(user_id), int(user_id)),
    ).fetchone()
    username, first_name = row if row else ("", "")
    if username:
        return f"@{html.escape(username)} (<code>{int(user_id)}</code>)"
    if first_name:
        return f"{html.escape(first_name)} (<code>{int(user_id)}</code>)"
    return f"<code>{int(user_id)}</code>"


def audit(action: str, target_id: int | None = None, details: str = ""):
    db.execute(
        "INSERT INTO admin_audit(admin_id, action, target_id, details, ts) VALUES (?,?,?,?,?)",
        (OWNER_ID, action, target_id, details[:1000], int(time.time())),
    )
    db.commit()

def record_service(service: str, success: bool):
    db.execute(
        """INSERT INTO service_stats(service, requests, successes, failures)
           VALUES (?,1,?,?)
           ON CONFLICT(service) DO UPDATE SET
             requests=requests+1,
             successes=successes+excluded.successes,
             failures=failures+excluded.failures""",
        (service, int(success), int(not success)),
    )
    db.commit()


def record_feature_usage(feature: str, user_id: int):
    """Считает успешные использования функций глобально и по каждому пользователю."""
    now = int(time.time())
    db.execute(
        """INSERT INTO feature_usage(feature, uses, updated_at) VALUES (?,1,?)
           ON CONFLICT(feature) DO UPDATE SET
             uses=uses+1, updated_at=excluded.updated_at""",
        (feature, now),
    )
    db.execute(
        """INSERT INTO user_feature_usage(user_id, feature, uses, updated_at)
           VALUES (?, ?, 1, ?)
           ON CONFLICT(user_id, feature) DO UPDATE SET
             uses=uses+1, updated_at=excluded.updated_at""",
        (int(user_id), feature, now),
    )
    db.commit()

async def safe_panel_edit(message: Message, *args, **kwargs):
    """Ignore only Telegram's harmless 'message is not modified' response."""
    try:
        return await message.edit_text(*args, **kwargs)
    except TelegramBadRequest as exc:
        if "message is not modified" in str(exc).lower():
            return None
        raise


def record_error(source: str, error: Exception | str):
    db.execute(
        "INSERT INTO bot_errors(source, details, ts) VALUES (?,?,?)",
        (source[:100], clean_error(error) if isinstance(error, Exception) else str(error)[:1000],
         int(time.time())),
    )
    db.commit()

def fmt_date(ts):
    return time.strftime("%d.%m.%Y %H:%M", time.gmtime(ts + 3 * 3600)) if ts else "нет данных"

def find_profile_id(query: str):
    """Ищет пользователя как в CRM, так и в сохранённых Telegram Business чатах."""
    query = (query or "").strip()
    if not query:
        return None
    raw = query
    username = query.lstrip("@").lower()

    if raw.isdigit():
        uid = int(raw)
        row = db.execute(
            """SELECT user_id FROM user_profiles WHERE user_id=?
               UNION SELECT sender_id FROM msgs WHERE sender_id=?
               UNION SELECT chat_id FROM msgs WHERE chat_id=?
               LIMIT 1""", (uid, uid, uid)
        ).fetchone()
        return row[0] if row else None

    row = db.execute(
        """SELECT user_id FROM user_profiles
           WHERE lower(username)=? OR lower(first_name)=?
           ORDER BY last_active_at DESC LIMIT 1""",
        (username, raw.lower()),
    ).fetchone()
    if row:
        return row[0]

    # Если профиль ещё не создан, ищем по имени, сохранённому из Business-чата.
    row = db.execute(
        """SELECT COALESCE(sender_id, chat_id) FROM msgs
           WHERE lower(sender)=? OR lower(sender) LIKE ?
           ORDER BY created_at DESC LIMIT 1""",
        (raw.lower(), f"%{raw.lower()}%"),
    ).fetchone()
    return row[0] if row and row[0] else None


def setting(key: str, default: bool = True) -> bool:
    if OWNER_ID is None:
        return default
    row = db.execute("SELECT value FROM bot_settings WHERE owner_id=? AND key=?", (OWNER_ID, key)).fetchone()
    return row[0] == "1" if row else default


def set_setting(key: str, value: bool):
    db.execute("INSERT OR REPLACE INTO bot_settings VALUES (?,?,?)", (OWNER_ID, key, "1" if value else "0"))
    db.commit()


def setting_value(key: str, default: str = "0") -> str:
    if OWNER_ID is None:
        return default
    row = db.execute("SELECT value FROM bot_settings WHERE owner_id=? AND key=?", (OWNER_ID, key)).fetchone()
    return row[0] if row else default


def set_setting_value(key: str, value: str):
    db.execute("INSERT OR REPLACE INTO bot_settings VALUES (?,?,?)", (OWNER_ID, key, str(value)))
    db.commit()


def log_event(conn_id: str, chat_id: int, sender: str, event_type: str):
    """Записывает событие (message/edited/deleted) для статистики /stats."""
    db.execute(
        "INSERT INTO events (conn_id, chat_id, sender, event_type, ts) VALUES (?,?,?,?,?)",
        (conn_id, chat_id, sender, event_type, int(time.time())),
    )
    db.commit()


def get_lang(chat_id: int) -> str:
    row = db.execute("SELECT lang FROM users WHERE chat_id=?", (chat_id,)).fetchone()
    return row[0] if row else "ru"


def set_lang(chat_id: int, lang: str):
    db.execute(
        "INSERT OR REPLACE INTO users VALUES (?,?)", (chat_id, lang)
    )
    db.commit()


def extract_media(m: Message):
    if m.photo:
        return "photo", m.photo[-1].file_id
    if m.video:
        return "video", m.video.file_id
    if m.voice:
        return "voice", m.voice.file_id
    if m.video_note:
        return "video_note", m.video_note.file_id
    if m.document:
        return "document", m.document.file_id
    if m.audio:
        return "audio", m.audio.file_id
    if m.sticker:
        return "sticker", m.sticker.file_id
    return None, None


def owner_of(conn_id: str):
    row = db.execute(
        "SELECT owner_id, owner_chat FROM owners WHERE conn_id=?", (conn_id,)
    ).fetchone()
    return row or (None, None)


def has_admin_permission(user_id: int, permission: str) -> bool:
    if is_owner(user_id):
        return True
    admin = db.execute("SELECT 1 FROM bot_admins WHERE user_id=?", (user_id,)).fetchone()
    if not admin:
        return False
    row = db.execute("SELECT enabled FROM admin_permissions WHERE user_id=? AND permission=?", (user_id, permission)).fetchone()
    return bool(row[0]) if row else True


def is_admin(user_id: int) -> bool:
    """Проверяет наличие хотя бы одного действующего права администратора."""
    if is_owner(user_id):
        return True
    return db.execute(
        "SELECT 1 FROM bot_admins a WHERE a.user_id=? AND (NOT EXISTS (SELECT 1 FROM admin_permissions p WHERE p.user_id=a.user_id) OR EXISTS (SELECT 1 FROM admin_permissions p WHERE p.user_id=a.user_id AND p.enabled=1))",
        (user_id,),
    ).fetchone() is not None


def is_owner(user_id: int) -> bool:
    """Проверяет, что этот Telegram-пользователь — владелец бота.

    Если задана переменная окружения OWNER_ID — доступ только для неё,
    строго один конкретный Telegram ID. Это надёжнее: даже если бота
    подключат через business-режим с другого аккаунта, /contacts и
    /history останутся доступны только вам.
    Если OWNER_ID не задан — используется более мягкая проверка: доступ
    есть у любого, кто хоть раз подключал бота через Telegram для бизнеса.
    """
    if OWNER_ID is not None:
        return user_id == OWNER_ID
    row = db.execute(
        "SELECT 1 FROM owners WHERE owner_id=? LIMIT 1", (user_id,)
    ).fetchone()
    return row is not None


def merge_imported_database(source_path: str) -> tuple[str, dict]:
    """Проверяет резервную SQLite-базу и безопасно объединяет старые записи."""
    source = sqlite3.connect(source_path)
    source.row_factory = sqlite3.Row
    try:
        integrity = source.execute("PRAGMA integrity_check").fetchone()[0]
        if integrity != "ok":
            raise ValueError(f"Проверка SQLite не пройдена: {integrity}")
        source_tables = {r[0] for r in source.execute(
            "SELECT name FROM sqlite_master WHERE type='table'"
        )}
        required = {"msgs", "users", "events", "owners"}
        if not required.issubset(source_tables):
            raise ValueError("Это не база бота: отсутствуют обязательные таблицы.")
        backup_path = os.path.join(
            DB_DIR, "messages.before-import-" + time.strftime("%Y%m%d-%H%M%S") + ".db"
        )
        backup = sqlite3.connect(backup_path)
        try:
            db.commit()
            db.backup(backup)
        finally:
            backup.close()

        db.execute("ATTACH DATABASE ? AS importdb", (source_path,))
        imported = {}
        try:
            db.execute("BEGIN")
            allowed = ("msgs", "users", "events", "owners", "bot_settings", "user_profiles")
            for table in allowed:
                if table not in source_tables:
                    continue
                target_exists = db.execute(
                    "SELECT 1 FROM main.sqlite_master WHERE type='table' AND name=?",
                    (table,)
                ).fetchone()
                if not target_exists:
                    continue
                source_cols = {r[1] for r in db.execute(f'PRAGMA importdb.table_info("{table}")')}
                target_cols = [r[1] for r in db.execute(f'PRAGMA main.table_info("{table}")')]
                common = [c for c in target_cols if c in source_cols]
                if table == "events" and "id" in common:
                    common.remove("id")  # генерируем новые ID, чтобы не терять старые события
                if not common:
                    continue
                before = db.execute(f'SELECT COUNT(*) FROM main."{table}"').fetchone()[0]
                columns = ", ".join(f'"{c}"' for c in common)
                db.execute(
                    f'INSERT OR IGNORE INTO main."{table}" ({columns}) '
                    f'SELECT {columns} FROM importdb."{table}"'
                )
                after = db.execute(f'SELECT COUNT(*) FROM main."{table}"').fetchone()[0]
                imported[table] = max(0, after - before)
            db.commit()
        except Exception:
            db.rollback()
            raise
        finally:
            db.execute("DETACH DATABASE importdb")
        return backup_path, imported
    finally:
        source.close()


def register_user(user):
    """Регистрирует только человека, который начал личный диалог с ботом."""
    if user is None:
        return
    now = int(time.time())
    db.execute(
        """INSERT INTO user_profiles
               (user_id, first_name, username, registered_at, last_active_at, started)
           VALUES (?, ?, ?, ?, ?, 1)
           ON CONFLICT(user_id) DO UPDATE SET
             first_name=excluded.first_name,
             username=excluded.username,
             last_active_at=excluded.last_active_at,
             started=1""",
        (user.id, user.full_name or "", user.username or "", now, now),
    )
    user_limit_row(user.id)
    db.commit()


def register_business_contact(user):
    """Сохраняет собеседника Business отдельно от пользователей бота."""
    if user is None:
        return
    now = int(time.time())
    db.execute(
        """INSERT INTO business_contacts
               (user_id, first_name, username, first_seen_at, last_seen_at, message_count)
           VALUES (?, ?, ?, ?, ?, 1)
           ON CONFLICT(user_id) DO UPDATE SET
             first_name=excluded.first_name,
             username=excluded.username,
             last_seen_at=excluded.last_seen_at,
             message_count=business_contacts.message_count+1""",
        (user.id, user.full_name or "", user.username or "", now, now),
    )
    db.commit()


def user_limit_row(user_id: int):
    row = db.execute(
        "SELECT plan, daily_limit, blocked, allow_mp3 FROM user_limits WHERE user_id=?",
        (user_id,),
    ).fetchone()
    if row is None:
        db.execute(
            "INSERT OR IGNORE INTO user_limits(user_id, plan, daily_limit, blocked, allow_mp3) VALUES (?, 'Unlimited', -1, 0, 1)",
            (user_id,),
        )
        db.commit()
        return ("Unlimited", -1, 0, 1)
    return row


def user_access_error(user_id: int, kind: str = "media") -> str | None:
    plan, daily_limit, blocked, allow_mp3 = user_limit_row(user_id)
    if OWNER_ID is not None and user_id == OWNER_ID:
        return None
    if blocked:
        return "⛔ Доступ к боту ограничен администратором."
    expiry = db.execute("SELECT subscription_until FROM user_limits WHERE user_id=?", (user_id,)).fetchone()
    if expiry and expiry[0] and expiry[0] < int(time.time()):
        return "⏳ Срок действия вашей подписки истёк. Обратитесь к администратору."
    if kind == "mp3" and not allow_mp3:
        return "⛔ Для вашего аккаунта скачивание MP3 отключено."
    today = time.strftime("%Y-%m-%d", time.gmtime())
    row = db.execute(
        "SELECT downloads FROM user_usage WHERE user_id=? AND day=?",
        (user_id, today),
    ).fetchone()
    used = row[0] if row else 0
    if daily_limit >= 0 and used >= daily_limit:
        return f"⏳ Дневной лимит исчерпан: {used}/{daily_limit}. Попробуйте завтра."
    return None


def record_user_download(user_id: int, delta: int = 1, service: str = "media"):
    today = time.strftime("%Y-%m-%d", time.gmtime())
    for _ in range(max(1, delta)):
        db.execute(
            "INSERT INTO download_history(user_id, service, created_at, success) VALUES (?,?,?,1)",
            (user_id, service, int(time.time())),
        )
    db.execute(
        """INSERT INTO user_usage(user_id, day, downloads) VALUES (?, ?, ?)
           ON CONFLICT(user_id, day) DO UPDATE SET downloads=MAX(0, downloads + ?)""",
        (user_id, today, max(0, delta), delta),
    )
    db.commit()


async def send_media(chat: int, mtype: str, file_id: str, caption: str):
    senders = {
        "photo": bot.send_photo,
        "video": bot.send_video,
        "voice": bot.send_voice,
        "document": bot.send_document,
        "audio": bot.send_audio,
    }
    if mtype in senders:
        await senders[mtype](chat, file_id, caption=caption)
    elif mtype == "video_note":
        await bot.send_video_note(chat, file_id)
        await bot.send_message(chat, caption)
    elif mtype == "sticker":
        await bot.send_sticker(chat, file_id)
        await bot.send_message(chat, caption)


LANG_NAMES = {"ru": "Русский", "uz": "Oʻzbekcha", "en": "English"}

LANG_KEYBOARD = InlineKeyboardMarkup(
    inline_keyboard=[[
        InlineKeyboardButton(text=name, callback_data=f"lang:{code}")
        for code, name in LANG_NAMES.items()
    ]]
)

TERMS_VERSION = "2026-12-22-v2"
TERMS_KEYBOARD = InlineKeyboardMarkup(inline_keyboard=[[
    InlineKeyboardButton(text="✅ Принимаю" , callback_data="terms:accept"),
    InlineKeyboardButton(text="❌ Не принимаю", callback_data="terms:decline"),
]])

TEXTS = {
    "choose_lang": {
        "ru": "Выберите язык:",
        "uz": "Tilni tanlang:",
        "en": "Choose your language:",
    },
    "consent_required": {
        "ru": "Сначала выберите язык и примите пользовательское соглашение через /start.",
        "uz": "Avval tilni tanlang va /start orqali foydalanuvchi kelishuvini qabul qiling.",
        "en": "Please choose a language and accept the Terms first using /start.",
    },
    "welcome": {
        "ru": (
            "Добро пожаловать! 👋\n"
            "🤖 Ваш помощник для переписок, загрузки медиа и музыки.\n\n"
            "🕵️‍♂️ Контроль переписки\n"
            "• Уведомляет, если собеседник редактирует или удаляет сообщение.\n"
            "• Сохраняет текст и медиа удалённых сообщений и присылает их вам.\n\n"
            "📥 Загрузка медиа по ссылке\n"
            "Отправьте ссылку — бот попробует скачать фото и видео с Instagram, TikTok, YouTube, Pinterest, Threads, X (Twitter) или VK.\n"
            "• Поддерживаются публикации и подборки Instagram.\n"
            "• Для YouTube можно выбрать доступное качество до 720p или скачать только аудио.\n\n"
            "🎵 Музыка\n"
            "• Отправьте название песни или исполнителя — получите варианты для выбора.\n\n"
            "💡 Как пользоваться\n"
            "• Для загрузки просто отправьте боту ссылку.\n"
            "• Для поиска музыки напишите название трека.\n"
            "• Для подключения к перепискам нажмите «🔌 Подключить», выберите «Автоматизация чатов» и укажите: @{username}"
        ),
        "uz": (
            "Xush kelibsiz! 👋\n"
            "🤖 Yozishmalar, media yuklab olish va musiqa uchun yordamchingiz.\n\n"
            "🕵️‍♂️ Yozishmalar nazorati\n"
            "• Suhbatdoshingiz xabarni tahrirlasa yoki o‘chirsa, sizga xabar beradi.\n"
            "• O‘chirilgan xabarlarning matni va mediasini saqlab, sizga yuboradi.\n\n"
            "📥 Havola orqali media yuklab olish\n"
            "Havolani yuboring — bot Instagram, TikTok, YouTube, Pinterest, Threads, X (Twitter) yoki VK dan foto va videolarni yuklab olishga harakat qiladi.\n"
            "• Instagram postlari va to‘plamlari qo‘llab-quvvatlanadi.\n"
            "• YouTube uchun 720p gacha mavjud sifatni tanlash yoki faqat audioni yuklab olish mumkin.\n\n"
            "🎵 Musiqa\n"
            "• Qo‘shiq yoki ijrochi nomini yuboring — tanlash uchun natijalar olasiz.\n\n"
            "💡 Qanday foydalanish kerak\n"
            "• Media yuklab olish uchun botga havolani yuboring.\n"
            "• Musiqa qidirish uchun trek nomini yozing.\n"
            "• Yozishmalarga ulanish uchun «🔌 Ulash» tugmasini bosing, «Chatlarni avtomatlashtirish»ni tanlang va quyidagini kiriting: @{username}"
        ),
        "en": (
            "Welcome! 👋\n"
            "🤖 Your assistant for chats, media downloads and music.\n\n"
            "🕵️‍♂️ Chat monitoring\n"
            "• Notifies you when someone edits or deletes a message.\n"
            "• Saves the text and media of deleted messages and sends them to you.\n\n"
            "📥 Media downloads by link\n"
            "Send a link and the bot will try to download photos and videos from Instagram, TikTok, YouTube, Pinterest, Threads, X (Twitter) or VK.\n"
            "• Instagram posts and collections are supported.\n"
            "• For YouTube, you can choose an available quality up to 720p or download audio only.\n\n"
            "🎵 Music\n"
            "• Send a song title or artist name to get results to choose from.\n\n"
            "💡 How to use\n"
            "• To download media, simply send the bot a link.\n"
            "• To search for music, type the track name.\n"
            "• To connect chats, tap «🔌 Connect», choose «Chatbots» and enter: @{username}"
        ),
    },
    "lang_set": {
        "ru": "Язык установлен: Русский",
        "uz": "Til tanlandi: Oʻzbekcha",
        "en": "Language set: English",
    },
    "connected": {
        "ru": "✅ Бот подключён к вашему аккаунту.",
        "uz": "✅ Bot hisobingizga ulandi.",
        "en": "✅ The bot is connected to your account.",
    },
    "media_from": {
        "ru": "📥 Медиа от {name}",
        "uz": "📥 {name} dan media",
        "en": "📥 Media from {name}",
    },
    "edited": {
        "ru": "{who} изменил(а) сообщение:\n\nСтарое:\n<blockquote>{old}</blockquote>\n\nНовое:\n<blockquote>{new}</blockquote>",
        "uz": "{who} xabarni tahrirladi:\n\nEski:\n<blockquote>{old}</blockquote>\n\nYangi:\n<blockquote>{new}</blockquote>",
        "en": "{who} edited a message:\n\nOld:\n<blockquote>{old}</blockquote>\n\nNew:\n<blockquote>{new}</blockquote>",
    },
    "no_saved_text": {
        "ru": "(исходный текст не сохранён)",
        "uz": "(asl matn saqlanmagan)",
        "en": "(original text not saved)",
    },
    "deleted": {
        "ru": "🗑 {name} удалил(а) сообщение",
        "uz": "🗑 {name} xabarni o'chirdi",
        "en": "🗑 {name} deleted a message",
    },
    "insta_downloading": {
        "ru": "⏳ Скачиваю...",
        "uz": "⏳ Yuklanmoqda...",
        "en": "⏳ Downloading...",
    },
    "insta_failed": {
        "ru": "⚠️ Сервер перегружен. Попробуйте скачать видео позже.",
        "uz": "⚠️ Server band. Iltimos, keyinroq qayta urinib ko'ring.",
        "en": "⚠️ The server is busy. Please try downloading again later.",
    },
    "media_from_contact": {
        "ru": "📥 {name} прислал(а) ссылку — вот медиа:",
        "uz": "📥 {name} havola yubordi — mana media:",
        "en": "📥 {name} sent a link — here's the media:",
    },
    "media_meta": {
        "ru": "👤 Автор: {author}\n📝 {description}",
        "uz": "👤 Muallif: {author}\n📝 {description}",
        "en": "👤 Author: {author}\n📝 {description}",
    },
    "media_meta_author_only": {
        "ru": "👤 Автор: {author}",
        "uz": "👤 Muallif: {author}",
        "en": "👤 Author: {author}",
    },
    "unsupported_link": {
        "ru": (
            "⛔️ Эта ссылка не поддерживается ботом.\n\n"
            "Что поддерживается?\n\n"
            "Instagram\n"
            "Фото, видео, карусели, истории и актуальное.\n\n"
            "TikTok\n"
            "Видео, фото и карусели.\n\n"
            "YouTube и YouTube Shorts\n"
            "Видео.\n\n"
            "Pinterest\n"
            "Фото и видео.\n\n"
            "Threads\n"
            "Текст, фото, видео, карусели и треды автора.\n\n"
            "Twitter / X\n"
            "Фото и видео из твитов.\n\n"
            "VK\n"
            "Видео и клипы.\n\n"
            "⚠️ Истории и актуальное Instagram иногда требуют, чтобы аккаунт "
            "был публичным — для закрытых профилей скачать не получится."
        ),
        "uz": (
            "⛔️ Ushbu havola bot tomonidan qo'llab-quvvatlanmaydi.\n\n"
            "Nima qo'llab-quvvatlanadi?\n\n"
            "Instagram\n"
            "Foto, video, karusellar, hikoyalar va dolzarblar.\n\n"
            "TikTok\n"
            "Video, foto va karusellar.\n\n"
            "YouTube va YouTube Shorts\n"
            "Video.\n\n"
            "Pinterest\n"
            "Foto va video.\n\n"
            "Threads\n"
            "Matn, foto, video, karusellar va muallif treadlari.\n\n"
            "Twitter / X\n"
            "Tvitlardagi foto va video.\n\n"
            "VK\n"
            "Video va kliplar.\n\n"
            "⚠️ Instagram hikoyalari va dolzarblari ba'zan akkaunt ochiq "
            "(public) bo'lishini talab qiladi — yopiq profillar uchun ishlamasligi mumkin."
        ),
        "en": (
            "⛔️ This link isn't supported by the bot.\n\n"
            "What's supported?\n\n"
            "Instagram\n"
            "Photos, videos, carousels, stories and highlights.\n\n"
            "TikTok\n"
            "Videos, photos and carousels.\n\n"
            "YouTube and YouTube Shorts\n"
            "Videos.\n\n"
            "Pinterest\n"
            "Photos and videos.\n\n"
            "Threads\n"
            "Text, photos, videos, carousels and author threads.\n\n"
            "Twitter / X\n"
            "Photos and videos from tweets.\n\n"
            "VK\n"
            "Videos and clips.\n\n"
            "⚠️ Instagram stories and highlights sometimes require the account "
            "to be public — private profiles may not work."
        ),
    },
    "not_owner": {
        "ru": "⛔️ Эта команда доступна только владельцу бота.",
        "uz": "⛔️ Bu buyruq faqat bot egasi uchun.",
        "en": "⛔️ This command is only available to the bot owner.",
    },
    "no_contacts": {
        "ru": "Пока нет сохранённых сообщений ни от кого.",
        "uz": "Hozircha hech kimdan saqlangan xabar yo'q.",
        "en": "No saved messages from anyone yet.",
    },
    "contacts_list": {
        "ru": "👥 Сохранённые собеседники:\n\n{list}",
        "uz": "👥 Saqlangan suhbatdoshlar:\n\n{list}",
        "en": "👥 Saved contacts:\n\n{list}",
    },
    "history_usage": {
        "ru": "Использование: /history <ID чата>\nID можно взять из команды /contacts",
        "uz": "Foydalanish: /history <chat ID>\nID ni /contacts buyrug'idan oling",
        "en": "Usage: /history <chat ID>\nGet the ID from /contacts",
    },
    "no_history": {
        "ru": "Для этого чата ничего не сохранено.",
        "uz": "Bu chat uchun hech narsa saqlanmagan.",
        "en": "Nothing saved for this chat.",
    },
    "history_start": {
        "ru": "📂 Найдено сообщений: {count}. Присылаю...",
        "uz": "📂 Topilgan xabarlar: {count}. Yuboryapman...",
        "en": "📂 Found {count} messages. Sending...",
    },
    "search_usage": {
        "ru": "Использование: /search <слово или фраза>",
        "uz": "Foydalanish: /search <so'z yoki ibora>",
        "en": "Usage: /search <word or phrase>",
    },
    "no_search_results": {
        "ru": "Ничего не найдено по запросу «{query}».",
        "uz": "«{query}» bo'yicha hech narsa topilmadi.",
        "en": "Nothing found for “{query}”.",
    },
    "search_start": {
        "ru": "🔎 Найдено совпадений: {count} (по запросу «{query}»)",
        "uz": "🔎 Topilgan moslar: {count} («{query}» bo'yicha)",
        "en": "🔎 Found {count} matches for “{query}”",
    },
    "search_row": {
        "ru": "👤 {sender} (чат {chat_id})\n{text}",
        "uz": "👤 {sender} ({chat_id}-chat)\n{text}",
        "en": "👤 {sender} (chat {chat_id})\n{text}",
    },
    "help_text": {
        "ru": (
            "🤖 Что умеет бот\n\n"
            "🕵️‍♂️ Контроль переписки: уведомления об изменении и удалении сообщений.\n\n"
            "📥 Загрузка фото и видео по ссылкам: Instagram, TikTok, YouTube, Pinterest, Threads, X (Twitter) и VK.\n"
            "Для YouTube можно выбрать качество до 720p или скачать только аудио.\n\n"
            "🎵 Музыка: отправьте название песни или исполнителя, чтобы найти варианты.\n"
            "/mp3 <ссылка> — скачать аудио с YouTube, YouTube Music или SoundCloud; для Spotify бот ищет трек на YouTube.\n\n"
            "Чтобы подключить контроль переписки: нажмите «🔌 Подключить», выберите «Автоматизация чатов» и укажите @{username}."
        ),
        "uz": (
            "🤖 Bot imkoniyatlari\n\n"
            "🕵️‍♂️ Yozishmalar nazorati: xabar tahrirlangani yoki o‘chirilgani haqida bildirishnoma.\n\n"
            "📥 Havola orqali foto va video yuklab olish: Instagram, TikTok, YouTube, Pinterest, Threads, X (Twitter) va VK.\n"
            "YouTube uchun 720p gacha sifatni tanlash yoki faqat audio yuklab olish mumkin.\n\n"
            "🎵 Musiqa: qo‘shiq yoki ijrochi nomini yuboring va natijalardan tanlang.\n"
            "/mp3 <havola> — YouTube, YouTube Music yoki SoundCloud’dan audio yuklab olish; Spotify havolasi bo‘yicha trek YouTube’dan qidiriladi.\n\n"
            "Yozishmalar nazoratini ulash uchun «🔌 Ulash»ni bosing, «Chatlarni avtomatlashtirish»ni tanlang va kiriting: @{username}."
        ),
        "en": (
            "🤖 Bot features\n\n"
            "🕵️‍♂️ Chat monitoring: notifications when messages are edited or deleted.\n\n"
            "📥 Download photos and videos from links: Instagram, TikTok, YouTube, Pinterest, Threads, X (Twitter) and VK.\n"
            "For YouTube, choose a quality up to 720p or download audio only.\n\n"
            "🎵 Music: send a song or artist name and choose from the results.\n"
            "/mp3 <link> — download audio from YouTube, YouTube Music or SoundCloud; Spotify tracks are searched on YouTube.\n\n"
            "To connect chat monitoring, tap «🔌 Connect», choose «Chatbots» and enter: @{username}."
        ),
    },
    "no_stats": {
        "ru": "Пока нет данных для статистики.",
        "uz": "Statistika uchun hali ma'lumot yo'q.",
        "en": "No data for statistics yet.",
    },
    "stats_title": {
        "ru": "📊 Статистика{scope}\n",
        "uz": "📊 Statistika{scope}\n",
        "en": "📊 Statistics{scope}\n",
    },
    "stats_scope_chat": {
        "ru": " (чат {chat_id})",
        "uz": " ({chat_id}-chat)",
        "en": " (chat {chat_id})",
    },
    "stats_row": {
        "ru": "\n👤 {sender}\n  💬 сообщений: {messages}\n  ✏️ правок: {edited}\n  🗑 удалений: {deleted}",
        "uz": "\n👤 {sender}\n  💬 xabarlar: {messages}\n  ✏️ tahrirlar: {edited}\n  🗑 o'chirishlar: {deleted}",
        "en": "\n👤 {sender}\n  💬 messages: {messages}\n  ✏️ edits: {edited}\n  🗑 deletions: {deleted}",
    },
    "mp3_usage": {
        "ru": "Отправьте /mp3 и название песни или ссылку. Поддерживаются YouTube, YouTube Music, SoundCloud и Spotify; Spotify ищется через музыкальный поиск.",
        "uz": "/mp3 bilan qo'shiq nomi yoki havolasini yuboring. YouTube, YouTube Music, SoundCloud va Spotify qo'llab-quvvatlanadi.",
        "en": "Send /mp3 with a song title or link. Supports YouTube, YouTube Music, SoundCloud and Spotify.",
    },
    "mp3_unsupported": {
        "ru": "⛔️ Эта ссылка не поддерживается для скачивания музыки.\nПоддерживаются: YouTube, YouTube Music, SoundCloud, Spotify",
        "uz": "⛔️ Bu havola musiqa yuklab olish uchun mos emas.\nQo'llab-quvvatlanadi: YouTube, YouTube Music, SoundCloud, Spotify",
        "en": "⛔️ This link isn't supported for music downloads.\nSupported: YouTube, YouTube Music, SoundCloud, Spotify",
    },
    "mp3_spotify_not_found": {
        "ru": "❌ Не удалось определить название трека по ссылке Spotify.",
        "uz": "❌ Spotify havolasi orqali trek nomini aniqlab bo'lmadi.",
        "en": "❌ Couldn't resolve the track name from the Spotify link.",
    },
}


def t(key: str, lang: str) -> str:
    return TEXTS[key].get(lang, TEXTS[key]["ru"])


VIDEO_EXTS = (".mp4", ".mov", ".webm", ".mkv", ".avi")


async def send_downloaded_file(target, path: str, caption: str | None, instagram: bool = False):
    """Отправляет видео только методом sendVideo; документный fallback запрещён."""
    if isinstance(target, Message):
        send_video = target.answer_video
        send_photo = target.answer_photo
        send_document = target.answer_document
    else:
        bot_, chat_id = target
        send_video = lambda file, caption=None: bot_.send_video(chat_id, file, caption=caption)
        send_photo = lambda file, caption=None: bot_.send_photo(chat_id, file, caption=caption)
        send_document = lambda file, caption=None: bot_.send_document(chat_id, file, caption=caption)

    lower_path = path.lower()
    is_video = lower_path.endswith(VIDEO_EXTS)
    file_size = os.path.getsize(path) if os.path.isfile(path) else 0
    if file_size <= 0:
        raise RuntimeError("Скачанный файл пустой или не найден.")

    if is_video:
        # Используем глобальный Bot с TELEGRAM_LOCAL_API_URL, если он настроен.
        # Не меняем кодек, разрешение, битрейт, контейнер или аудиодорожку.
        logging.info("Sending original video without transcoding (%s bytes)", file_size)
        try:
            await send_video(FSInputFile(path), caption=caption)
            return
        except TelegramBadRequest as exc:
            logging.warning("Telegram rejected video; document fallback is disabled: %s", clean_error(exc))
            raise RuntimeError(
                "Telegram не смог отправить этот файл именно как видео. "
                "Файл не отправлен документом, качество оригинала не изменялось."
            ) from exc

    try:
        await send_photo(FSInputFile(path), caption=caption)
    except TelegramBadRequest:
        await send_document(FSInputFile(path), caption=caption)


def build_meta_caption(meta: dict, lang: str, prefix: str = "") -> str:
    """Собирает подпись из префикса + автора + описания, обрезая под лимит Telegram (1024)."""
    author = meta.get("author") or ""
    description = meta.get("description") or ""
    if author and description:
        meta_text = t("media_meta", lang).format(author=author, description=description)
    elif author:
        meta_text = t("media_meta_author_only", lang).format(author=author)
    else:
        meta_text = ""

    parts = [p for p in (prefix, meta_text) if p]
    caption = "\n\n".join(parts)
    return caption if len(caption) <= 1024 else caption[:1021] + "…"


def who(user) -> str:
    """Форматирует отправителя как 'Имя (@username) [id]'."""
    return who_fields(user.full_name, user.username, user.id)


def who_fields(name: str, username: str | None, user_id: int | None) -> str:
    """Безопасно форматирует сохранённые данные отправителя."""
    safe_name = html.escape(name or "Неизвестный пользователь")
    uname = f" (@{html.escape(username)})" if username else ""
    uid = f" [{user_id}]" if user_id is not None else ""
    return f"{safe_name}{uname}{uid}"


def consent_is_current(user_id: int) -> bool:
    row = db.execute(
        "SELECT accepted_version FROM user_consents WHERE user_id=?", (user_id,)
    ).fetchone()
    return bool(row and row[0] == TERMS_VERSION)


def terms_text(lang: str) -> str:
    texts = {
        "ru": (
            "📄 <b>Пользовательское соглашение</b> (версия 2026-12-22)\\n\\n"
            "1. <b>Назначение.</b> Бот предоставляет инструменты поиска музыки, загрузки и обработки медиа, а также функции Telegram Business. Доступность функций может меняться.\\n\\n"
            "2. <b>Законное использование.</b> Используйте Бот только законно. Вы обязаны соблюдать авторские и смежные права, правила платформ и права других лиц. Загружайте и распространяйте только те материалы, на которые у вас есть права или разрешение.\\n\\n"
            "3. <b>Ответственность пользователя.</b> Вы самостоятельно отвечаете за запросы, загружаемые материалы, их хранение и дальнейшее использование. Запрещены мошенничество, спам, вредоносные действия, вмешательство в работу Бота и нарушение прав третьих лиц.\\n\\n"
            "4. <b>Telegram Business и конфиденциальность.</b> Функции сохранения, анализа, уведомлений об изменении или удалении сообщений применяйте только при наличии законных оснований и необходимых уведомлений/согласий. Не используйте их для незаконного наблюдения или распространения чужой переписки.\\n\\n"
            "5. <b>Данные.</b> Для работы могут обрабатываться Telegram ID, имя и username, выбранный язык, сведения о согласии, технические журналы, история запросов и использования функций, а также данные и файлы, необходимые для выполнения запроса. Данные используются для предоставления и защиты сервиса, поддержки и устранения ошибок. Сроки хранения и обращения по вопросам данных должны быть указаны в отдельной Политике конфиденциальности.\\n\\n"
            "6. <b>Сторонние сервисы.</b> Бот может обращаться к сторонним платформам. Их доступность, правила и контент контролируются соответствующими владельцами. Вы обязаны соблюдать правила этих платформ.\\n\\n"
            "7. <b>Доступность и ответственность.</b> Бот предоставляется «как есть». Возможны сбои, ограничения и изменения функций. В пределах, допускаемых законом, администрация не отвечает за действия пользователя, сторонние платформы и недоступность внешнего контента. Это не ограничивает права потребителей, которые нельзя исключить законом.\\n\\n"
            "8. <b>Ограничение доступа и изменения.</b> При нарушении условий или для защиты сервиса доступ может быть ограничен. При существенном обновлении соглашения может потребоваться повторное принятие новой версии.\\n\\n"
            "Нажимая «Принимаю», вы подтверждаете, что ознакомились с условиями и соглашаетесь с ними. Если не согласны — нажмите «Не принимаю» и не используйте Бот.\\n\\n"
            "Контакт администрации: укажите действующий контакт владельца Бота."
        ),
        "uz": (
            "📄 <b>Foydalanuvchi kelishuvi</b> (versiya 2026-12-22)\\n\\n"
            "1. <b>Xizmat.</b> Bot musiqa qidirish, media yuklab olish va qayta ishlash hamda Telegram Business funksiyalarini taqdim etadi. Funksiyalar o‘zgarishi mumkin.\\n\\n"
            "2. <b>Qonuniy foydalanish.</b> Botdan faqat qonuniy maqsadlarda foydalaning. Mualliflik huquqi, platformalar qoidalari va boshqa shaxslarning huquqlariga rioya qiling. Faqat foydalanish huquqingiz yoki ruxsatingiz bo‘lgan materiallarni yuklang va tarqating.\\n\\n"
            "3. <b>Foydalanuvchi javobgarligi.</b> So‘rovlaringiz, yuklangan materiallar, ularni saqlash va keyinchalik ishlatish uchun o‘zingiz javobgarsiz. Firibgarlik, spam, zararli harakatlar, Bot ishiga xalaqit berish va boshqalarning huquqlarini buzish taqiqlanadi.\\n\\n"
            "4. <b>Telegram Business va maxfiylik.</b> Xabarlarni saqlash, tahlil qilish, tahrirlash yoki o‘chirish haqida bildirish funksiyalaridan faqat qonuniy asos va zarur xabardor qilish/rozilik mavjud bo‘lganda foydalaning. Ularni noqonuniy kuzatuv yoki yozishmalarni tarqatish uchun ishlatmang.\\n\\n"
            "5. <b>Ma’lumotlar.</b> Bot ishlashi uchun Telegram ID, ism, username, til, rozilik haqidagi ma’lumot, texnik jurnallar, so‘rovlar va funksiyalardan foydalanish tarixi hamda so‘rovni bajarish uchun zarur ma’lumotlar qayta ishlanishi mumkin. Ular xizmatni ko‘rsatish, himoyalash, qo‘llab-quvvatlash va xatolarni tuzatish uchun ishlatiladi. Saqlash muddatlari va ma’lumotlar bo‘yicha murojaat tartibi alohida Maxfiylik siyosatida ko‘rsatilishi kerak.\\n\\n"
            "6. <b>Uchinchi tomon xizmatlari.</b> Bot tashqi platformalardan foydalanishi mumkin. Ularning ishlashi, qoidalari va kontenti tegishli egalari tomonidan boshqariladi.\\n\\n"
            "7. <b>Xizmat va javobgarlik.</b> Bot «qanday bo‘lsa, shunday» taqdim etiladi. Uzilishlar, cheklovlar va funksiyalar o‘zgarishi mumkin. Qonun ruxsat bergan doirada, administrator foydalanuvchi harakatlari yoki tashqi platformalar uchun javobgar emas. Qonun bilan kafolatlangan iste’molchi huquqlari cheklanmaydi.\\n\\n"
            "8. <b>Kirishni cheklash va o‘zgarishlar.</b> Qoidalar buzilganda yoki xizmat xavfsizligi uchun kirish cheklanishi mumkin. Muhim o‘zgarishlarda yangi versiyani qayta qabul qilish so‘ralishi mumkin.\\n\\n"
            "«Qabul qilaman» tugmasini bosish orqali shartlarni o‘qiganingizni va roziligingizni tasdiqlaysiz. Rozi bo‘lmasangiz, «Qabul qilmayman» tugmasini bosing va Botdan foydalanmang.\\n\\n"
            "Administrator bilan aloqa: Bot egasining amaldagi kontaktini kiriting."
        ),
        "en": (
            "📄 <b>Terms of Use</b> (version 2026-12-22)\\n\\n"
            "1. <b>Service.</b> The Bot provides music search, media downloading and processing, and Telegram Business features. Features may change.\\n\\n"
            "2. <b>Lawful use.</b> Use the Bot only for lawful purposes. You must respect copyright and related rights, platform rules, and other people's rights. Download or distribute only material you are entitled or authorized to use.\\n\\n"
            "3. <b>User responsibility.</b> You are responsible for your requests, uploaded materials, their storage, and subsequent use. Fraud, spam, harmful activity, interference with the Bot, and infringement of third-party rights are prohibited.\\n\\n"
            "4. <b>Telegram Business and privacy.</b> Use message-saving, analysis, and edit/deletion notification features only where you have a lawful basis and have provided any required notices/obtained any required consent. Do not use them for unlawful surveillance or disclosure of private conversations.\\n\\n"
            "5. <b>Data.</b> To operate the Bot, it may process your Telegram ID, name and username, selected language, consent record, technical logs, request and feature-use history, and data/files needed to fulfil a request. Data is used to provide and secure the service, support users, and fix errors. Retention periods and data-subject contact procedures must be set out in a separate Privacy Policy.\\n\\n"
            "6. <b>Third-party services.</b> The Bot may interact with third-party platforms. Their availability, rules, and content are controlled by their respective providers. You must comply with those providers' terms.\\n\\n"
            "7. <b>Availability and liability.</b> The Bot is provided 'as is'. Outages, restrictions, and feature changes may occur. To the extent permitted by law, the administrator is not responsible for user actions, third-party platforms, or unavailable external content. This does not exclude mandatory consumer rights.\\n\\n"
            "8. <b>Suspension and updates.</b> Access may be restricted for violations or service protection. Material updates may require acceptance of a new version.\\n\\n"
            "By pressing 'I Agree', you confirm that you have read and accept these Terms. If you disagree, press 'I Do Not Agree' and do not use the Bot.\\n\\n"
            "Administrator contact: insert the Bot owner's current contact details."
        ),
    }
    return texts.get(lang, texts["ru"])


def terms_keyboard(lang: str) -> InlineKeyboardMarkup:
    labels = {
        "ru": ("✅ Принимаю", "❌ Не принимаю"),
        "uz": ("✅ Qabul qilaman", "❌ Qabul qilmayman"),
        "en": ("✅ I Agree", "❌ I Do Not Agree"),
    }
    accept, decline = labels.get(lang, labels["ru"])
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text=accept, callback_data="terms:accept"),
        InlineKeyboardButton(text=decline, callback_data="terms:decline"),
    ]])


class ConsentMiddleware(BaseMiddleware):
    async def __call__(self, handler, event, data):
        user = getattr(event, "from_user", None)
        if not user or is_owner(user.id) or consent_is_current(user.id):
            return await handler(event, data)
        if isinstance(event, Message):
            if (event.text or "").split(maxsplit=1)[0].split("@")[0] == "/start" if event.text else False:
                return await handler(event, data)
            lang = get_lang(event.chat.id)
            await event.answer(t("consent_required", lang))
            return None
        if isinstance(event, CallbackQuery):
            allowed = (event.data or "").startswith("lang:") or (event.data or "").startswith("terms:")
            if allowed:
                return await handler(event, data)
            await event.answer(t("consent_required", get_lang(event.message.chat.id) if event.message else "ru"), show_alert=True)
            return None
        return await handler(event, data)


dp.message.middleware(ConsentMiddleware())
dp.callback_query.middleware(ConsentMiddleware())


@dp.message(CommandStart())
async def on_start(m: Message):
    register_user(m.from_user)
    lang = get_lang(m.chat.id)
    if consent_is_current(m.from_user.id):
        me = await bot.get_me()
        return await m.answer(t("welcome", lang).format(username=me.username))
    await m.answer(t("choose_lang", lang), reply_markup=LANG_KEYBOARD)


def panel_home_text(user_id: int) -> str:
    """Компактная главная страница панели с актуальными показателями."""
    users = db.execute("SELECT COUNT(*) FROM user_profiles WHERE started=1").fetchone()[0]
    active = db.execute(
        "SELECT COUNT(*) FROM user_profiles WHERE started=1 AND last_active_at>=?",
        (int(time.time()) - 86400,),
    ).fetchone()[0]
    downloads = db.execute(
        "SELECT COUNT(*) FROM download_history WHERE success=1"
    ).fetchone()[0]
    role = "Владелец" if is_owner(user_id) else "Администратор"
    return (
        "🛠 <b>YASHIRIN BOT · CONTROL CENTER</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"🔐 Роль: <b>{role}</b>\n"
        "📡 Система управления ботом\n\n"
        "📈 <b>Краткая статистика</b>\n"
        f"👥 Пользователей: <b>{users}</b>\n"
        f"🟢 Активны за 24 часа: <b>{active}</b>\n"
        f"📥 Успешных загрузок: <b>{downloads}</b>\n\n"
        "Выберите нужный раздел ниже."
    )


def panel_keyboard(user_id: int):
    # Разделы сгруппированы по задачам; права доступа проверяются отдельно.
    groups = [
        [
            ("users", "👥 Пользователи", "users"),
            ("subscriptions", "💎 Подписки", "subscriptions"),
        ],
        [
            ("search", "🔎 Поиск", "search"),
            ("blacklist", "🚫 Чёрный список", "blacklist"),
        ],
        [
            ("analytics", "📊 Аналитика", "analytics"),
            ("server", "🖥 Сервер и ошибки", "server"),
        ],
        [
            ("features", "🧩 Функции", "features"),
            ("youtube_quality", "🎞 Качество YouTube", "youtube_quality"),
        ],
        [
            ("spam", "🛡 Антиспам", "antispam"),
            ("broadcast", "📣 Рассылка", "broadcast"),
        ],
        [
            ("storage", "💾 Хранилище", "storage"),
            ("settings", "⚙️ Настройки", "settings"),
        ],
        [
            ("audit", "🧾 Журнал действий", "audit"),
            ("language", "🌐 Язык", "settings"),
        ],
    ]
    rows = []
    for group in groups:
        row = [
            InlineKeyboardButton(text=label, callback_data=f"panel:{action}")
            for action, label, permission in group
            if has_admin_permission(user_id, permission)
        ]
        if row:
            rows.append(row)
    if is_owner(user_id):
        rows.insert(0, [InlineKeyboardButton(
            text="👑 Управление администраторами",
            callback_data="panel:admins",
        )])
        if has_admin_permission(user_id, "export"):
            rows.append([InlineKeyboardButton(
                text="📤 Экспорт истории",
                callback_data="panel:export",
            )])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def features_keyboard():
    names = [
        ("media", "📥 Все загрузки медиа"),
        ("platform_youtube", "▶️ YouTube"),
        ("platform_instagram", "📸 Instagram"),
        ("platform_tiktok", "🎵 TikTok"),
        ("platform_pinterest", "📌 Pinterest"),
        ("platform_threads", "🧵 Threads"),
        ("platform_twitter", "𝕏 X / Twitter"),
        ("platform_vk", "🔵 VK"),
        ("mp3", "🎧 MP3"),
        ("monitor", "🕵️ Отслеживание правок/удалений"),
        ("alerts", "🚨 Оповещения сервера"),
    ]
    rows = [[InlineKeyboardButton(text=f"{'🟢' if setting(k) else '⚪'} {name}", callback_data=f"toggle:{k}")] for k,name in names]
    rows.append([InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def user_panel_text(user_id: int) -> str:
    """Личная панель пользователя: тариф, лимит и статистика использования."""
    today = time.strftime("%Y-%m-%d", time.gmtime())
    row = db.execute(
        "SELECT plan, daily_limit, blocked, allow_mp3, subscription_until FROM user_limits WHERE user_id=?",
        (user_id,),
    ).fetchone()
    plan, daily_limit, blocked, allow_mp3, expiry = row or ("Free", 10, 0, 1, None)
    used_row = db.execute(
        "SELECT downloads FROM user_usage WHERE user_id=? AND day=?",
        (user_id, today),
    ).fetchone()
    used = used_row[0] if used_row else 0
    remaining = "∞" if daily_limit < 0 else str(max(0, daily_limit - used))
    total = db.execute(
        "SELECT COUNT(*) FROM download_history WHERE user_id=? AND success=1",
        (user_id,),
    ).fetchone()[0]
    stats = dict(db.execute(
        "SELECT service, COUNT(*) FROM download_history WHERE user_id=? AND success=1 GROUP BY service",
        (user_id,),
    ).fetchall())
    pdf_count = stats.get("Photo to PDF", 0)
    expiry_text = time.strftime("%d.%m.%Y", time.localtime(expiry)) if expiry else "без срока"
    status = "Заблокирован" if blocked else "Активен"
    return (
        "👤 <b>МОЙ КАБИНЕТ · YASHIRIN BOT</b>\n"
        "━━━━━━━━━━━━━━━━━━━━\n"
        f"🟢 Статус: <b>{status}</b>\n"
        f"💎 Тариф: <b>{html.escape(str(plan))}</b>\n"
        f"📅 Подписка до: <b>{expiry_text}</b>\n\n"
        "📊 <b>Использование сегодня</b>\n"
        f"📥 Операций: <b>{used}</b>\n"
        f"🔋 Осталось: <b>{remaining}</b>\n"
        f"🎧 MP3: <b>{'включён' if allow_mp3 else 'выключен'}</b>\n\n"
        "📚 <b>Статистика за всё время</b>\n"
        f"📦 Всего успешных операций: <b>{total}</b>\n"
        f"📄 Фото → PDF: <b>{pdf_count}</b>\n"
        f"▶️ YouTube: <b>{stats.get('YouTube', 0)}</b>\n"
        f"🎵 MP3: <b>{stats.get('MP3', 0)}</b>\n\n"
        "Чтобы узнать команды и возможности бота, нажмите «Помощь»."
    )


def user_panel_keyboard():
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔄 Обновить", callback_data="userpanel:refresh"),
         InlineKeyboardButton(text="❔ Помощь", callback_data="userpanel:help")],
    ])


@dp.message(Command("my"))
async def on_user_panel(m: Message):
    register_user(m.from_user)
    await m.answer(user_panel_text(m.from_user.id), parse_mode="HTML", reply_markup=user_panel_keyboard())


@dp.callback_query(F.data.startswith("userpanel:"))
async def user_panel_action(c: CallbackQuery):
    action = c.data.split(":", 1)[1]
    if action == "refresh":
        await c.message.edit_text(user_panel_text(c.from_user.id), parse_mode="HTML", reply_markup=user_panel_keyboard())
        await c.answer("Обновлено")
    elif action == "help":
        lang = get_lang(c.message.chat.id)
        me = await bot.get_me()
        await c.message.answer(t("help_text", lang).format(username=me.username))
        await c.answer()


@dp.message(Command("panel"))
async def on_panel(m: Message):
    register_user(m.from_user)
    # Автоматически показываем панель в соответствии с ролью Telegram ID.
    if is_admin(m.from_user.id):
        await m.answer(
            panel_home_text(m.from_user.id),
            parse_mode="HTML",
            reply_markup=panel_keyboard(m.from_user.id),
        )
    else:
        await m.answer(
            user_panel_text(m.from_user.id),
            parse_mode="HTML",
            reply_markup=user_panel_keyboard(),
        )


@dp.message(Command("games"))
async def on_games_test(m: Message):
    # The preview Mini App is exposed only to the configured bot owner.
    if not is_owner(m.from_user.id):
        await m.answer("Тестовая версия Yashirin Games доступна только владельцу бота.")
        return
    if not GAMES_TEST_URL:
        await m.answer("Тестовая игра ещё не настроена. Обратитесь к администратору.")
        return
    keyboard = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(
            text="🎮 Открыть Yashirin Games",
            web_app=WebAppInfo(url=GAMES_TEST_URL),
        )
    ]])
    await m.answer(
        "Тестовая версия Yashirin Games. Открой игру кнопкой ниже.",
        reply_markup=keyboard,
    )


_pending_admin_add: set[int] = set()


@dp.callback_query(F.data.startswith("panel:"))
async def panel_action(c: CallbackQuery):
    if not is_admin(c.from_user.id):
        return await c.answer("Доступ запрещён", show_alert=True)
    action = c.data.split(":",1)[1]
    if action in {"admins", "export", "admin_add"} and not is_owner(c.from_user.id):
        return await c.answer("Это действие доступно только владельцу.", show_alert=True)
    # Сразу закрываем индикатор ожидания Telegram после нажатия кнопки.
    await c.answer()
    permission_for_action = {
        "users": "users", "youtube_quality": "youtube_quality", "search": "search", "broadcast": "broadcast",
        "subscriptions": "subscriptions", "blacklist": "blacklist",
        "spam": "antispam", "analytics": "analytics", "server": "server",
        "audit": "audit", "features": "features", "storage": "storage",
        "settings": "settings", "language": "settings", "export": "export",
    }
    required_permission = permission_for_action.get(action)
    if required_permission and not has_admin_permission(c.from_user.id, required_permission):
        return await c.answer("У вас нет права на этот раздел.", show_alert=True)
    lang = get_lang(c.message.chat.id)
    if action == "admins":
        rows = db.execute("SELECT user_id, added_by, created_at FROM bot_admins ORDER BY created_at").fetchall()
        lines = ["👑 Управление администраторами", "", "Выберите администратора для настройки прав:"]
        buttons = [[InlineKeyboardButton(text=f"👤 {uid}", callback_data=f"adminmgr:open:{uid}")] for uid, _, _ in rows]
        if not rows:
            lines.append("Дополнительных администраторов пока нет.")
        buttons += [[InlineKeyboardButton(text="➕ Выдать права администратора", callback_data="panel:admin_add")],
                    [InlineKeyboardButton(text="🔄 Обновить", callback_data="panel:admins")],
                    [InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")]]
        await safe_panel_edit(c.message, "\n".join(lines), parse_mode="HTML", reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons))
    elif action == "admin_add":
        _pending_admin_add.add(c.from_user.id)
        await c.message.answer("Отправьте Telegram ID пользователя, которому нужно выдать права администратора:", reply_markup=ForceReply(selective=True))
    elif action == "home":
        await safe_panel_edit(c.message, panel_home_text(c.from_user.id), parse_mode="HTML", reply_markup=panel_keyboard(c.from_user.id))
    elif action == "youtube_quality":
        cap = int(setting_value("youtube_quality_cap", "0"))
        options = [(0, "Автоматически — максимум доступного"), (360, "360p"), (480, "480p"), (720, "720p"), (1080, "1080p"), (1440, "1440p"), (2160, "2160p")]
        buttons = [[InlineKeyboardButton(text=("🟢 " if cap == value else "") + label, callback_data=f"ytq:set:{value}")] for value, label in options]
        buttons.append([InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")])
        await safe_panel_edit(c.message, "🎞 Глобальное качество YouTube\n\nВыбранный предел действует для ВСЕХ пользователей. Администратор меняет общую настройку бота.", reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons))
    elif action == "settings":
        await safe_panel_edit(c.message, "⚙️ Настройки бота", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="🌐 Выбрать язык", callback_data="panel:language")],[InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")]]))
    elif action == "language":
        await safe_panel_edit(c.message, "🌐 Выберите язык:", reply_markup=LANG_KEYBOARD)
    elif action == "features":
        await safe_panel_edit(c.message, "🧩 Управление функциями (нажми для переключения):", reply_markup=features_keyboard())
    elif action == "storage":
        # Use the same absolute path as SQLite; include uncheckpointed WAL data.
        size = sum(os.path.getsize(path) for path in (DB_PATH, DB_PATH + "-wal") if os.path.isfile(path))
        count = db.execute("SELECT COUNT(*) FROM msgs").fetchone()[0]
        events = db.execute("SELECT COUNT(*) FROM events").fetchone()[0]
        await safe_panel_edit(c.message, f"💾 Хранилище\nБаза данных: {size/1024/1024:.2f} МБ\nСообщений: {count}\nСобытий: {events}", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="🧹 Очистить историю старше 180 дней", callback_data="storage:cleanup")],[InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")]]))
    elif action == "users":
        rows = db.execute(
            """SELECT p.user_id, p.first_name, p.username,
                      COALESCE(l.plan, 'Unlimited'), COALESCE(l.daily_limit, -1),
                      COALESCE(l.blocked, 0), COALESCE(l.allow_mp3, 1),
                      COALESCE(u.downloads, 0),
                      COALESCE(f.yt, 0), COALESCE(f.ig, 0), COALESCE(f.mp3, 0),
                      COALESCE(f.music_search, 0), COALESCE(f.music_download, 0),
                      COALESCE(pdf.pdf_count, 0)
               FROM user_profiles p
               LEFT JOIN user_limits l ON l.user_id=p.user_id
               LEFT JOIN user_usage u ON u.user_id=p.user_id AND u.day=?
               LEFT JOIN (
                   SELECT user_id,
                       SUM(CASE WHEN feature='youtube_video' THEN uses ELSE 0 END) AS yt,
                       SUM(CASE WHEN feature='instagram_video' THEN uses ELSE 0 END) AS ig,
                       SUM(CASE WHEN feature='mp3_download' THEN uses ELSE 0 END) AS mp3,
                       SUM(CASE WHEN feature='music_search' THEN uses ELSE 0 END) AS music_search,
                       SUM(CASE WHEN feature='music_search_download' THEN uses ELSE 0 END) AS music_download
                   FROM user_feature_usage GROUP BY user_id
               ) f ON f.user_id=p.user_id
               LEFT JOIN (
                   SELECT user_id, COUNT(*) AS pdf_count
                   FROM download_history
                   WHERE service='Photo to PDF' AND success=1
                   GROUP BY user_id
               ) pdf ON pdf.user_id=p.user_id
               WHERE p.started=1
               ORDER BY p.registered_at DESC LIMIT 30""",
            (time.strftime("%Y-%m-%d", time.gmtime()),),
        ).fetchall()
        lines = [
            f"{uid} | {html.escape('@' + username if username else (name or 'Без имени'))} | {html.escape(plan)} | "
            f"{used}/{limit if limit >= 0 else '∞'} | "
            f"{'БЛОК' if blocked else 'активен'} | MP3: {'да' if mp3 else 'нет'}\n"
            f"   📊 YT:{yt} IG:{ig} MP3:{mp3_uses} Поиск:{music_search} Треки:{music_download} PDF:{pdf_count}"
            for uid, name, username, plan, limit, blocked, mp3, used, yt, ig, mp3_uses, music_search, music_download, pdf_count in rows
        ]
        help_text = (
            "👥 Управление пользователями\n\n"
            + ("\n".join(lines) if lines else "Пользователей пока нет.")
            + "\n\n⚙️ Команды администратора\n"
            "<code>/users</code> — список пользователей\n"
            "<code>/limit ID ЧИСЛО</code> — дневной лимит\n"
            "<code>/plan ID free|premium|vip</code> — тариф\n"
            "<code>/unlimited ID</code> — безлимит\n"
            "<code>/ban ID</code> — блокировка\n"
            "<code>/unban ID</code> — разблокировка"
        )
        await safe_panel_edit(c.message, help_text, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(
            inline_keyboard=[
                [InlineKeyboardButton(text="🔎 Поиск", callback_data="panel:search"), InlineKeyboardButton(text="🚫 Чёрный список", callback_data="panel:blacklist")],
                [InlineKeyboardButton(text="💎 Подписки", callback_data="panel:subscriptions")],
                [InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")]
            ]
        ))
    elif action == "search":
        await safe_panel_edit(c.message, "🔎 Поиск пользователя\n\n<code>/searchuser имя</code>\n<code>/searchuser @username</code>\n<code>/searchuser 123456789</code>\n\nКарточка: <code>/user ID</code>", parse_mode="HTML", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="👥 Пользователи", callback_data="panel:users")],[InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")]]))
    elif action == "broadcast":
        await safe_panel_edit(c.message, "📣 Рассылка всем зарегистрированным пользователям\n\nОтправь отдельным сообщением:\n<code>/broadcast Текст сообщения</code>\n\nПолучатели — только пользователи, которые нажали /start. Business-контакты исключены.", parse_mode="HTML", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")]]))
    elif action == "subscriptions":
        await safe_panel_edit(c.message, "💎 Управление подписками\n\n<code>/plan ID free 30</code> — Free на 30 дней\n<code>/plan ID premium 30</code> — Premium на 30 дней\n<code>/plan ID vip 30</code> — VIP на 30 дней\n<code>/unlimited ID</code> — безлимит без срока\n<code>/user ID</code> — карточка и срок действия.\nЕсли дни не указаны, тариф назначается без срока.", parse_mode="HTML", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="🔎 Поиск", callback_data="panel:search")],[InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")]]))
    elif action == "blacklist":
        blocked = db.execute("SELECT l.user_id,COALESCE(p.first_name,''),COALESCE(p.username,'') FROM user_limits l LEFT JOIN user_profiles p ON p.user_id=l.user_id WHERE l.blocked=1 ORDER BY l.user_id LIMIT 30").fetchall()
        lines=["🚫 Чёрный список",""]
        buttons=[]
        for uid,name,username in blocked:
            label='@'+username if username else (name or 'Без имени')
            lines.append(f"• {html.escape(label)} — <code>{uid}</code>")
            buttons.append([InlineKeyboardButton(text=f"Разблокировать {uid}",callback_data=f"blacklist:unban:{uid}")])
        if not blocked: lines.append("Заблокированных пользователей нет.")
        buttons += [[InlineKeyboardButton(text="➕ Заблокировать: /ban ID",callback_data="panel:banhelp")],[InlineKeyboardButton(text="⬅️ Назад",callback_data="panel:home")]]
        await safe_panel_edit(c.message, "\n".join(lines),parse_mode="HTML",reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons))
    elif action == "banhelp":
        await safe_panel_edit(c.message, "🚫 Блокировка: <code>/ban USER_ID</code>\nРазблокировка: <code>/unban USER_ID</code>",parse_mode="HTML",reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="🚫 Чёрный список",callback_data="panel:blacklist")],[InlineKeyboardButton(text="⬅️ Назад",callback_data="panel:home")]]))
    elif action == "spam":
        enabled=setting("spam_protection",True)
        await safe_panel_edit(c.message, "🛡 Защита от спама\n\nСтатус: "+('Включена' if enabled else 'Выключена')+"\nЛимит: 8 сообщений за 10 секунд.",parse_mode="HTML",reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="Выключить" if enabled else "Включить",callback_data="spam:toggle")],[InlineKeyboardButton(text="⬅️ Назад",callback_data="panel:home")]]))
    elif action == "analytics":
        total=db.execute("SELECT COUNT(*) FROM user_profiles WHERE started=1").fetchone()[0]
        active=db.execute("SELECT COUNT(*) FROM user_profiles WHERE started=1 AND last_active_at>=?",(int(time.time())-86400,)).fetchone()[0]
        downloads=db.execute("SELECT COUNT(*) FROM download_history WHERE success=1").fetchone()[0]
        services=db.execute("SELECT service,requests,successes,failures FROM service_stats ORDER BY requests DESC LIMIT 10").fetchall()
        feature_labels = {
            "youtube_video": "Скачивание видео YouTube",
            "instagram_video": "Скачивание видео Instagram",
            "mp3_download": "Скачивание MP3 по ссылке",
            "music_search": "Поиск музыки",
            "music_search_download": "Скачивание найденной музыки",
        }
        feature_rows = db.execute("SELECT feature, uses FROM feature_usage ORDER BY uses DESC, feature").fetchall()
        lines=["📊 Аналитика","",f"Пользователей: {total}",f"Активны за 24 часа: {active}",f"Успешных загрузок: {downloads}","","📌 Использование функций:"]
        lines += [f"• {html.escape(feature_labels.get(k, k))} — {n} раз" for k,n in feature_rows] or ["Пока нет данных по функциям."]
        lines += ["","👤 Активность по пользователям:"]
        user_totals = db.execute(
            """SELECT u.user_id, SUM(u.uses) AS total,
                      COALESCE(p.first_name, bc.first_name, '') AS first_name,
                      COALESCE(p.username, bc.username, '') AS username
               FROM user_feature_usage u
               LEFT JOIN user_profiles p ON p.user_id=u.user_id
               LEFT JOIN business_contacts bc ON bc.user_id=u.user_id
               GROUP BY u.user_id ORDER BY total DESC, u.user_id LIMIT 20"""
        ).fetchall()
        lines += [
            f"• {html.escape('@' + username if username else (name or 'Без имени'))} (<code>{uid}</code>) — {total} использ."
            for uid, total, name, username in user_totals
        ] or ["Пока нет пользовательской статистики."]
        lines += ["","Популярные сервисы:"]
        lines += [f"• {html.escape(a)} — {b} запросов, успешно {c}, ошибок {d}" for a,b,c,d in services] or ["Статистика сервисов пока пуста."]
        await safe_panel_edit(c.message, "\n".join(lines),parse_mode="HTML",reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="🖥 Ошибки",callback_data="panel:server")],[InlineKeyboardButton(text="⬅️ Назад",callback_data="panel:home")]]))
    elif action == "server":
        count=db.execute("SELECT COUNT(*) FROM bot_errors").fetchone()[0]
        recent=db.execute("SELECT source,details,ts FROM bot_errors ORDER BY id DESC LIMIT 5").fetchall()
        lines=["🖥 Сервер и ошибки","",f"Ошибок в журнале: {count}","Полная статистика CPU/RAM/диска: <code>/server</code>","Все ошибки: <code>/errors</code>",""]
        lines += [f"• {fmt_date(ts)} [{html.escape(source or '')}] {html.escape((details or '')[:160])}" for source,details,ts in recent] or ["Ошибок пока нет."]
        await safe_panel_edit(c.message, "\n".join(lines),parse_mode="HTML",reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="🔄 Обновить",callback_data="panel:server")],[InlineKeyboardButton(text="⬅️ Назад",callback_data="panel:home")]]))
    elif action == "audit":
        rows=db.execute("SELECT admin_id,action,target_id,details,ts FROM admin_audit ORDER BY id DESC LIMIT 15").fetchall()
        lines=["🧾 <b>Журнал действий администратора</b>","<i>Имена и @username вместо непонятных ID</i>",""]
        for admin_id, act, target, details, ts in rows:
            detail_text = details or ""
            changed_by = re.search(r"changed_by=(\d+)", detail_text)
            actor_id = int(changed_by.group(1)) if changed_by else admin_id
            if changed_by:
                detail_text = detail_text.replace(changed_by.group(0), "изменил")
            actor = audit_user_label(actor_id) if actor_id else "Система"
            target_label = audit_user_label(target) if target else ""
            lines.append(
                f"• <b>{fmt_date(ts)}</b>\n"
                f"👤 Кто: {actor}\n"
                f"⚙️ Действие: <code>{html.escape(act)}</code>"
                + (f"\n🎯 Кого: {target_label}" if target else "")
                + (f"\n📝 Детали: {html.escape(detail_text)}" if detail_text else "")
            )
            lines.append("")
        if not rows:
            lines.append("Записей пока нет.")
        await safe_panel_edit(c.message, "\n".join(lines),parse_mode="HTML",reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="🔄 Обновить",callback_data="panel:audit")],[InlineKeyboardButton(text="⬅️ Назад",callback_data="panel:home")]]))
    elif action == "export":
        rows = db.execute("SELECT conn_id,chat_id,msg_id,sender,text,mtype,file_id FROM msgs WHERE conn_id IN (SELECT conn_id FROM owners WHERE owner_id=?) ORDER BY chat_id,msg_id", (c.from_user.id,)).fetchall()
        buf = io.StringIO(); writer = csv.writer(buf); writer.writerow(["connection_id","chat_id","message_id","sender","text","media_type","telegram_file_id"]); writer.writerows(rows)
        data = io.BytesIO(buf.getvalue().encode("utf-8-sig")); data.name = "message_history.csv"
        await bot.send_document(c.message.chat.id, FSInputFile(data, filename="message_history.csv"), caption=f"Экспорт истории: {len(rows)} записей")



@dp.message(F.reply_to_message, F.text, lambda m: bool(m.from_user and m.from_user.id in _pending_admin_add))
async def admin_add_from_button(m: Message):
    owner_id = m.from_user.id
    if not is_owner(owner_id):
        _pending_admin_add.discard(owner_id)
        return await m.answer("⛔ Доступ запрещён.")
    raw_id = (m.text or "").strip()
    if not raw_id.isdigit() or int(raw_id) <= 0:
        return await m.answer("Нужен числовой Telegram ID. Нажмите кнопку добавления и попробуйте снова.")
    uid = int(raw_id)
    if is_owner(uid):
        return await m.answer("Это ID владельца. Его нельзя добавлять как отдельного администратора.")
    cur = db.execute("INSERT OR IGNORE INTO bot_admins(user_id, added_by, created_at) VALUES (?,?,?)", (uid, owner_id, int(time.time())))
    if cur.rowcount:
        db.executemany("INSERT OR IGNORE INTO admin_permissions(user_id,permission,enabled) VALUES (?,?,1)", [(uid, key) for key, _ in ADMIN_PERMISSION_LABELS])
    db.commit()
    _pending_admin_add.discard(owner_id)
    if cur.rowcount:
        audit("admin_add", uid, f"added_by={owner_id}")
        await m.answer(f"✅ Пользователю <code>{uid}</code> выданы права администратора.", parse_mode="HTML")
    else:
        await m.answer(f"ℹ️ Пользователь <code>{uid}</code> уже является администратором.", parse_mode="HTML")


@dp.message(Command("admins"))
async def list_admins(m: Message):
    if not m.from_user or not is_owner(m.from_user.id):
        return await m.answer("⛔ Управлять администраторами может только владелец.")
    rows = db.execute("SELECT user_id, added_by, created_at FROM bot_admins ORDER BY created_at").fetchall()
    lines = ["👑 Администраторы бота", ""]
    lines += [f"• <code>{uid}</code> — добавлен {fmt_date(created)} (добавил {added})" for uid, added, created in rows]
    if not rows:
        lines.append("Дополнительных администраторов пока нет.")
    await m.answer("\n".join(lines), parse_mode="HTML")


@dp.message(Command("admin_add"))
async def add_admin(m: Message):
    if not m.from_user or not is_owner(m.from_user.id):
        return await m.answer("⛔ Добавлять администраторов может только владелец.")
    parts = (m.text or "").split()
    if len(parts) != 2 or not parts[1].isdigit():
        return await m.answer("Использование: /admin_add USER_ID")
    uid = int(parts[1])
    if uid <= 0 or is_owner(uid):
        return await m.answer("Этот ID нельзя добавить как отдельного администратора.")
    cur = db.execute("INSERT OR IGNORE INTO bot_admins(user_id, added_by, created_at) VALUES (?,?,?)", (uid, m.from_user.id, int(time.time())))
    if cur.rowcount:
        db.executemany("INSERT OR IGNORE INTO admin_permissions(user_id,permission,enabled) VALUES (?,?,1)", [(uid, key) for key, _ in ADMIN_PERMISSION_LABELS])
    db.commit()
    audit("admin_add", uid, f"added_by={m.from_user.id}")
    await m.answer(f"✅ Администратор <code>{uid}</code> добавлен.", parse_mode="HTML")


@dp.message(Command("admin_remove"))
async def remove_admin(m: Message):
    if not m.from_user or not is_owner(m.from_user.id):
        return await m.answer("⛔ Удалять администраторов может только владелец.")
    parts = (m.text or "").split()
    if len(parts) != 2 or not parts[1].isdigit():
        return await m.answer("Использование: /admin_remove USER_ID")
    uid = int(parts[1])
    if is_owner(uid):
        return await m.answer("⛔ Главного владельца удалить нельзя.")
    cur = db.execute("DELETE FROM bot_admins WHERE user_id=?", (uid,))
    db.commit()
    if cur.rowcount:
        audit("admin_remove", uid, f"removed_by={m.from_user.id}")
        await m.answer(f"✅ Администратор <code>{uid}</code> удалён.", parse_mode="HTML")
    else:
        await m.answer("Такого администратора в списке нет.")


@dp.callback_query(F.data.startswith("adminmgr:"))
async def admin_manager_callbacks(c: CallbackQuery):
    if not is_owner(c.from_user.id):
        return await c.answer("Только владелец может управлять администраторами.", show_alert=True)
    parts = c.data.split(":")
    action = parts[1]
    if action == "open":
        uid = int(parts[2])
        if not db.execute("SELECT 1 FROM bot_admins WHERE user_id=?", (uid,)).fetchone():
            return await c.answer("Администратор не найден.", show_alert=True)
        rows = db.execute("SELECT permission, enabled FROM admin_permissions WHERE user_id=?", (uid,)).fetchall()
        current = {key: bool(value) for key, value in rows}
        buttons = []
        permission_row = []
        for key, label in ADMIN_PERMISSION_LABELS:
            enabled = current.get(key, True)
            permission_row.append(InlineKeyboardButton(text=f"{'🟢' if enabled else '⚪'} {label}", callback_data=f"adminmgr:toggle:{uid}:{key}"))
            if len(permission_row) == 2:
                buttons.append(permission_row)
                permission_row = []
        if permission_row:
            buttons.append(permission_row)
        buttons += [[InlineKeyboardButton(text="🗑 Отозвать доступ", callback_data=f"adminmgr:revoke:{uid}")],
                    [InlineKeyboardButton(text="⬅️ К списку", callback_data="panel:admins")]]
        await c.message.edit_text(f"🧑‍✈️ Настройка администратора <code>{uid}</code>\n\nНажимай на права, чтобы включать или отключать их.", parse_mode="HTML", reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons))
        return await c.answer()
    if action == "toggle":
        uid, key = int(parts[2]), parts[3]
        if key not in {k for k, _ in ADMIN_PERMISSION_LABELS}:
            return await c.answer("Неизвестное право.", show_alert=True)
        row = db.execute("SELECT enabled FROM admin_permissions WHERE user_id=? AND permission=?", (uid, key)).fetchone()
        enabled = not bool(row[0]) if row else False
        db.execute("INSERT INTO admin_permissions(user_id,permission,enabled) VALUES (?,?,?) ON CONFLICT(user_id,permission) DO UPDATE SET enabled=excluded.enabled", (uid, key, int(enabled)))
        db.commit()
        audit("admin_permission", uid, f"{key}={'on' if enabled else 'off'}")
        await c.answer("Право включено" if enabled else "Право отключено")
        rows = db.execute("SELECT permission, enabled FROM admin_permissions WHERE user_id=?", (uid,)).fetchall()
        current = {k: bool(v) for k, v in rows}
        buttons = []
        permission_row = []
        for k, label in ADMIN_PERMISSION_LABELS:
            permission_row.append(InlineKeyboardButton(text=f"{'🟢' if current.get(k, True) else '⚪'} {label}", callback_data=f"adminmgr:toggle:{uid}:{k}"))
            if len(permission_row) == 2:
                buttons.append(permission_row)
                permission_row = []
        if permission_row:
            buttons.append(permission_row)
        buttons += [[InlineKeyboardButton(text="🗑 Отозвать доступ", callback_data=f"adminmgr:revoke:{uid}")],[InlineKeyboardButton(text="⬅️ К списку", callback_data="panel:admins")]]
        await c.message.edit_text(f"🧑‍✈️ Настройка администратора <code>{uid}</code>\n\nНажимай на права, чтобы включать или отключать их.", parse_mode="HTML", reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons))
        return
    if action == "revoke":
        uid = int(parts[2])
        db.execute("DELETE FROM admin_permissions WHERE user_id=?", (uid,))
        cur = db.execute("DELETE FROM bot_admins WHERE user_id=?", (uid,))
        db.commit()
        if cur.rowcount:
            audit("admin_remove", uid, f"removed_by={c.from_user.id}")
        await c.answer("Доступ отозван" if cur.rowcount else "Администратор не найден", show_alert=True)
        rows = db.execute("SELECT user_id FROM bot_admins ORDER BY created_at").fetchall()
        buttons = [[InlineKeyboardButton(text=f"👤 {r[0]}", callback_data=f"adminmgr:open:{r[0]}")] for r in rows]
        buttons += [[InlineKeyboardButton(text="➕ Выдать права администратора", callback_data="panel:admin_add")],[InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")]]
        await c.message.edit_text("👑 Управление администраторами\n\nВыберите администратора для настройки прав:" if rows else "👑 Управление администраторами\n\nДополнительных администраторов пока нет.", reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons))


@dp.callback_query(F.data.startswith("blacklist:unban:"))
async def panel_blacklist_unban(c: CallbackQuery):
    if not is_admin(c.from_user.id): return await c.answer("Доступ запрещён",show_alert=True)
    try: uid=int(c.data.rsplit(":",1)[1])
    except ValueError: return await c.answer("Неверный ID",show_alert=True)
    user_limit_row(uid)
    db.execute("UPDATE user_limits SET blocked=0 WHERE user_id=?",(uid,)); db.commit()
    audit("unban",uid,"Разблокировка из панели")
    await c.answer("Пользователь разблокирован")
    blocked=db.execute("SELECT l.user_id,COALESCE(p.first_name,''),COALESCE(p.username,'') FROM user_limits l LEFT JOIN user_profiles p ON p.user_id=l.user_id WHERE l.blocked=1 ORDER BY l.user_id LIMIT 30").fetchall()
    lines=["🚫 Чёрный список",""]; buttons=[]
    for bid,name,username in blocked:
        label='@'+username if username else (name or 'Без имени')
        lines.append(f"• {html.escape(label)} — <code>{bid}</code>")
        buttons.append([InlineKeyboardButton(text=f"Разблокировать {bid}",callback_data=f"blacklist:unban:{bid}")])
    if not blocked: lines.append("Заблокированных пользователей нет.")
    buttons.append([InlineKeyboardButton(text="⬅️ Назад",callback_data="panel:home")])
    await c.message.edit_text("\n".join(lines),parse_mode="HTML",reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons))

@dp.callback_query(F.data == "spam:toggle")
async def panel_spam_toggle(c: CallbackQuery):
    if not is_admin(c.from_user.id): return await c.answer("Доступ запрещён",show_alert=True)
    set_setting("spam_protection",not setting("spam_protection",True))
    enabled=setting("spam_protection",True)
    audit("spam_protection",None,"enabled" if enabled else "disabled")
    await c.answer("Защита включена" if enabled else "Защита выключена")
    await c.message.edit_text("🛡 Защита от спама\n\nСтатус: "+('Включена' if enabled else 'Выключена')+"\nЛимит: 8 сообщений за 10 секунд.",parse_mode="HTML",reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="Выключить" if enabled else "Включить",callback_data="spam:toggle")],[InlineKeyboardButton(text="⬅️ Назад",callback_data="panel:home")]]))

@dp.callback_query(F.data.startswith("ytq:set:"))
async def set_global_youtube_quality(c: CallbackQuery):
    if not has_admin_permission(c.from_user.id, "youtube_quality"):
        return await c.answer("Нет права изменять общее качество YouTube.", show_alert=True)
    try:
        cap = int(c.data.rsplit(":", 1)[1])
    except ValueError:
        return await c.answer("Некорректное качество.", show_alert=True)
    if cap not in {0, 360, 480, 720, 1080, 1440, 2160}:
        return await c.answer("Недопустимое качество.", show_alert=True)
    set_setting_value("youtube_quality_cap", str(cap))
    audit("youtube_quality_cap", None, f"global_cap={cap or 'auto'} changed_by={c.from_user.id}")
    options = [(0, "Автоматически — максимум доступного"), (360, "360p"), (480, "480p"), (720, "720p"), (1080, "1080p"), (1440, "1440p"), (2160, "2160p")]
    buttons = [[InlineKeyboardButton(text=("🟢 " if cap == value else "") + label, callback_data=f"ytq:set:{value}")] for value, label in options]
    buttons.append([InlineKeyboardButton(text="⬅️ Назад", callback_data="panel:home")])
    await c.answer("Общая настройка обновлена для всех пользователей.")
    await c.message.edit_text("🎞 Глобальное качество YouTube\n\nВыбранный предел действует для ВСЕХ пользователей.", reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons))


@dp.callback_query(F.data.startswith("toggle:"))
async def toggle_feature(c: CallbackQuery):
    if not is_owner(c.from_user.id):
        return await c.answer("Доступ запрещён", show_alert=True)
    key = c.data.split(":",1)[1]
    if key not in {"media","platform_youtube","platform_instagram","platform_tiktok","platform_pinterest","platform_threads","platform_twitter","platform_vk","mp3","monitor","alerts"}:
        return await c.answer()
    set_setting(key, not setting(key))
    await c.message.edit_reply_markup(reply_markup=features_keyboard())
    await c.answer("Настройка сохранена")


@dp.callback_query(F.data == "storage:cleanup")
async def storage_cleanup(c: CallbackQuery):
    if not is_owner(c.from_user.id):
        return await c.answer("Доступ запрещён", show_alert=True)
    cutoff = int(time.time()) - 180*86400
    # Сначала очищаем старые события; историю сообщений без даты не удаляем автоматически.
    cur = db.execute("DELETE FROM events WHERE ts < ?", (cutoff,)); db.commit()
    await c.message.edit_text(f"🧹 Удалено старых событий: {cur.rowcount}. История сообщений сохранена.", reply_markup=panel_keyboard(c.from_user.id))
    await c.answer()


@dp.message(Command("terms"))
async def on_terms_command(m: Message):
    lang = get_lang(m.chat.id)
    await m.answer(terms_text(lang), parse_mode="HTML", reply_markup=terms_keyboard(lang))


@dp.message(Command("help"))
async def on_help(m: Message):
    lang = get_lang(m.chat.id)
    me = await bot.get_me()
    await m.answer(t("help_text", lang).format(username=me.username))


@dp.callback_query(F.data.startswith("lang:"))
async def on_lang_chosen(c: CallbackQuery):
    lang = c.data.split(":", 1)[1]
    if lang not in LANG_NAMES:
        return await c.answer("Unknown language", show_alert=True)
    set_lang(c.message.chat.id, lang)
    await c.message.edit_text(t("lang_set", lang))
    await c.message.answer(terms_text(lang), parse_mode="HTML", reply_markup=terms_keyboard(lang))
    await c.answer()


@dp.callback_query(F.data.startswith("terms:"))
async def on_terms_action(c: CallbackQuery):
    action = c.data.split(":", 1)[1]
    lang = get_lang(c.message.chat.id)
    if action == "accept":
        db.execute(
            "INSERT OR REPLACE INTO user_consents(user_id, language, accepted_version, accepted_at) VALUES (?,?,?,?)",
            (c.from_user.id, lang, TERMS_VERSION, int(time.time())),
        )
        db.commit()
        me = await bot.get_me()
        await c.message.edit_text(
            "✅ " + {"ru": "Соглашение принято.", "uz": "Kelishuv qabul qilindi.", "en": "Terms accepted."}.get(lang, "Соглашение принято.")
        )
        await c.message.answer(t("welcome", lang).format(username=me.username))
        await c.answer()
    elif action == "decline":
        await c.message.edit_text(
            {"ru": "Вы отказались от соглашения. Доступ к функциям Бота закрыт. Чтобы вернуться, отправьте /start.",
             "uz": "Siz kelishuvni rad etdingiz. Bot funksiyalariga kirish yopildi. Qayta boshlash uchun /start yuboring.",
             "en": "You declined the Terms. Bot features remain unavailable. Send /start to try again."}.get(lang, "Вы отказались от соглашения.")
        )
        await c.answer()
    else:
        await c.answer()


def format_uptime(seconds: float) -> str:
    total = int(seconds)
    days, rem = divmod(total, 86400)
    hours, rem = divmod(rem, 3600)
    minutes, _ = divmod(rem, 60)
    return f"{days} дн. {hours} ч. {minutes} мин."


def _read_android_cpu_percent() -> float:
    """Reads CPU utilization from /proc/stat (works on Linux/Railway and Termux)."""
    try:
        with open("/proc/stat", "r", encoding="utf-8") as f:
            values = [int(x) for x in f.readline().split()[1:]]
        idle = values[3] + (values[4] if len(values) > 4 else 0)
        total = sum(values)
        time.sleep(0.1)
        with open("/proc/stat", "r", encoding="utf-8") as f:
            values2 = [int(x) for x in f.readline().split()[1:]]
        idle2 = values2[3] + (values2[4] if len(values2) > 4 else 0)
        total2 = sum(values2)
        total_delta = total2 - total
        idle_delta = idle2 - idle
        if total_delta <= 0:
            return 0.0
        return max(0.0, min(100.0, (total_delta - idle_delta) / total_delta * 100.0))
    except (OSError, ValueError, IndexError):
        return 0.0


def _read_linux_stats() -> dict:
    cpu = _read_android_cpu_percent()

    # RAM: /proc/meminfo доступен в данном окружении Termux.
    meminfo = {}
    with open("/proc/meminfo", "r", encoding="utf-8") as f:
        for line in f:
            if ":" not in line:
                continue
            key, value = line.split(":", 1)
            match = re.search(r"\d+", value)
            if match:
                meminfo[key] = int(match.group()) * 1024
    ram_total = meminfo.get("MemTotal", 0)
    ram_available = meminfo.get("MemAvailable", meminfo.get("MemFree", 0))
    ram_used = max(0, ram_total - ram_available)
    ram_percent = (ram_used / ram_total * 100) if ram_total else 0.0

    # Disk space available to the Termux app.
    disk = shutil.disk_usage(os.path.expanduser("~"))
    return {
        "cpu": cpu,
        "ram_used": ram_used,
        "ram_total": ram_total,
        "ram_percent": ram_percent,
        "disk_used": disk.used,
        "disk_total": disk.total,
        "disk_free": disk.free,
        "disk_percent": (disk.used / disk.total * 100) if disk.total else 0.0,
    }


async def collect_server_stats() -> dict:
    return await asyncio.to_thread(_read_linux_stats)


def format_bytes(value: int) -> str:
    units = ("Б", "КБ", "МБ", "ГБ", "ТБ")
    amount = float(value)
    for unit in units:
        if amount < 1024 or unit == units[-1]:
            return f"{amount:.1f} {unit}"
        amount /= 1024
    return f"{amount:.1f} ТБ"


@dp.message(Command("server"))
async def on_server(m: Message):
    lang = get_lang(m.chat.id)
    if not is_owner(m.from_user.id):
        await m.answer(t("not_owner", lang))
        return
    try:
        stats = await collect_server_stats()
        uptime = format_uptime(time.monotonic() - STARTED_AT)
        error_count = db.execute("SELECT COUNT(*) FROM bot_errors").fetchone()[0]
        text = (
            "🖥 Состояние сервера\n\n"
            f"⚙️ CPU: {stats['cpu']:.1f}%\n"
            f"🧠 RAM: {format_bytes(stats['ram_used'])} / "
            f"{format_bytes(stats['ram_total'])} ({stats['ram_percent']:.1f}%)\n"
            f"💾 Диск: {format_bytes(stats['disk_used'])} / "
            f"{format_bytes(stats['disk_total'])} ({stats['disk_percent']:.1f}%)\n"
            f"📦 Свободно на диске: {format_bytes(stats['disk_free'])}\n"
            f"📥 Активных загрузок: {ACTIVE_DOWNLOADS}\n"
            f"⚠️ Ошибок в журнале: {error_count}\n"
            f"⏱ Бот работает: {uptime}"
        )
        await m.answer(text, parse_mode="HTML")
    except Exception:
        logging.exception("Не удалось получить статистику сервера")
        await m.answer("⚠️ Не удалось получить данные сервера. Проверьте, что система поддерживает /proc.")


async def server_monitor():
    while True:
        try:
            stats = await collect_server_stats()
            alerts = []
            if stats["cpu"] >= 90:
                alerts.append(("cpu", f"CPU загружен на {stats['cpu']:.1f}%"))
            if stats["ram_percent"] >= 90:
                alerts.append(("ram", f"Используется {stats['ram_percent']:.1f}% RAM"))
            if stats["disk_percent"] >= 90:
                alerts.append(("disk", f"Занято {stats['disk_percent']:.1f}% диска"))

            # Если задан OWNER_ID, уведомления отправляются только этому владельцу.
            # Иначе используем владельцев, зарегистрированных в базе данных.
            if OWNER_ID is not None and setting("alerts"):
                owners = [(OWNER_ID, OWNER_ID)]
            else:
                owners = db.execute(
                    "SELECT DISTINCT owner_id, owner_chat FROM owners WHERE owner_id IS NOT NULL"
                ).fetchall()
            now = time.monotonic()
            for alert_key, alert_text in alerts:
                last_sent = ALERT_COOLDOWN.get(alert_key, 0)
                if now - last_sent < 1800:
                    continue
                for owner_id, owner_chat in owners:
                    target = owner_chat or owner_id
                    if target:
                        try:
                            await bot.send_message(
                                target,
                                f"⚠️ Предупреждение сервера\n{alert_text}",
                                parse_mode="HTML",
                            )
                        except Exception:
                            logging.exception("Не удалось отправить уведомление о нагрузке")
                ALERT_COOLDOWN[alert_key] = now
        except asyncio.CancelledError:
            raise
        except Exception:
            logging.exception("Ошибка фонового мониторинга сервера")
        await asyncio.sleep(60)


@dp.message(Command("importdb"))
async def cmd_importdb(m: Message):
    if not m.from_user or not is_owner(m.from_user.id):
        return
    if m.chat.type != "private":
        await m.answer("Команду /importdb отправь боту в личном чате.")
        return
    PENDING_DB_IMPORTS.add(m.from_user.id)
    await m.answer(
        "Отправь следующим сообщением старый файл messages.db как документ. "
        "Я проверю целостность, сделаю резервную копию текущей базы и объединю записи. "
        "Текущие данные не будут удалены."
    )


PHOTO_ALBUMS: dict[str, list[Message]] = {}
PHOTO_ALBUM_TASKS: dict[str, asyncio.Task] = {}

async def _make_photo_pdf(messages: list[Message], chat_id: int):
    """Собирает одно или несколько фото Telegram в многостраничный PDF."""
    from PIL import Image, ImageOps
    status = await bot.send_message(chat_id, "📄 Собираю фотографии в PDF…")
    download_bot = Bot(TOKEN)
    try:
        with tempfile.TemporaryDirectory(prefix="photo_pdf_") as temp_dir:
            pages = []
            for index, message in enumerate(messages, start=1):
                if not message.photo:
                    continue
                source_path = os.path.join(temp_dir, f"source_{index}")
                jpg_path = os.path.join(temp_dir, f"photo_{index}.jpg")
                # Всегда скачиваем через официальный облачный Bot API:
                # Local Bot API может вернуть абсолютный путь внутри другого контейнера Railway.
                await download_bot.download(message.photo[-1], destination=source_path)
                # Нормализуем любое поддерживаемое изображение в настоящий JPEG.
                with Image.open(source_path) as source:
                    jpg_image = ImageOps.exif_transpose(source).convert("RGB")
                    jpg_image.save(jpg_path, format="JPEG", quality=95, optimize=True)
                    jpg_image.close()
                with Image.open(jpg_path) as converted:
                    pages.append(converted.convert("RGB").copy())
            if not pages:
                raise ValueError("В сообщении нет фотографий.")
            pdf_path = os.path.join(temp_dir, "photos.pdf")
            pages[0].save(pdf_path, "PDF", save_all=True, append_images=pages[1:], resolution=150.0)
            for page in pages:
                page.close()
            await bot.send_document(
                chat_id, FSInputFile(pdf_path, filename="photos.pdf"),
                caption=f"✅ Готово! PDF создан: {len(pages)} фото — {len(pages)} страниц.",
            )
            # Считаем одну успешную операцию на каждый готовый PDF (альбом = 1).
            user = messages[0].from_user if messages else None
            if user:
                record_user_download(user.id, service="Photo to PDF")
        try:
            await status.delete()
        except Exception:
            pass
    except Exception as exc:
        logging.exception("Photo to PDF conversion failed")
        await status.edit_text(f"❌ Не удалось создать PDF: {clean_error(exc)}")
    finally:
        await download_bot.session.close()

async def _finish_photo_album(key: str):
    try:
        await asyncio.sleep(1.2)
        messages = PHOTO_ALBUMS.pop(key, [])
        if messages:
            messages.sort(key=lambda item: item.message_id)
            await _make_photo_pdf(messages, messages[0].chat.id)
    finally:
        PHOTO_ALBUM_TASKS.pop(key, None)

@dp.message(F.photo, lambda m: m.chat.type == "private" and not m.business_connection_id)
async def convert_photo_to_pdf(m: Message):
    """Фото, отправленные боту, автоматически превращаются в PDF; альбом — в один файл."""
    if not m.media_group_id:
        await _make_photo_pdf([m], m.chat.id)
        return
    key = f"{m.chat.id}:{m.media_group_id}"
    PHOTO_ALBUMS.setdefault(key, []).append(m)
    if key not in PHOTO_ALBUM_TASKS:
        PHOTO_ALBUM_TASKS[key] = asyncio.create_task(_finish_photo_album(key))

@dp.message(
    lambda m: (
        m.chat.type == "private"
        and m.from_user is not None
        and not is_owner(m.from_user.id)
        and not m.business_connection_id
        and any((
            m.photo, m.video, m.animation, m.document, m.audio,
            m.voice, m.video_note, m.sticker,
        ))
    )
)
async def reject_user_media(m: Message):
    """Не принимает пользовательские вложения и не сохраняет их в базе."""
    await m.answer(
        "⛔ Отправка фото, видео, аудио, голосовых, кружков, GIF, "
        "стикеров и файлов отключена. Отправляйте только текст или ссылку."
    )


@dp.message(F.document)
async def receive_database_import(m: Message):
    if not m.from_user or m.from_user.id not in PENDING_DB_IMPORTS:
        return
    if not is_owner(m.from_user.id):
        PENDING_DB_IMPORTS.discard(m.from_user.id)
        return
    doc = m.document
    if not doc.file_name or not doc.file_name.lower().endswith((".db", ".sqlite", ".sqlite3")):
        await m.answer("Нужен файл messages.db в формате SQLite (.db).")
        return
    if doc.file_size and doc.file_size > 20 * 1024 * 1024:
        await m.answer("Файл слишком большой для импорта через Telegram (лимит 20 МБ).")
        PENDING_DB_IMPORTS.discard(m.from_user.id)
        return
    PENDING_DB_IMPORTS.discard(m.from_user.id)
    temp_path = None
    status = await m.answer("Получила файл. Проверяю SQLite и готовлю резервную копию…")
    try:
        fd, temp_path = tempfile.mkstemp(prefix="db_import_", suffix=".db")
        os.close(fd)
        # The local Bot API stores downloaded files inside its own container.
        # Keep this small SQLite import on the public Bot API so it remains
        # downloadable even when the bot and Local Bot API use separate volumes.
        download_bot = Bot(TOKEN)
        try:
            await download_bot.download(doc, destination=temp_path)
        finally:
            await download_bot.session.close()
        backup_path, imported = merge_imported_database(temp_path)
        summary = "\n".join(f"{name}: +{count}" for name, count in imported.items())
        await status.edit_text(
            "Импорт завершён. Старые записи объединены с текущей базой.\n"
            f"Резервная копия: {os.path.basename(backup_path)}\n{summary or 'Новых записей не добавлено.'}"
        )
    except Exception as e:
        logging.exception("Database import failed")
        await status.edit_text("Импорт не выполнен: " + clean_error(e))
    finally:
        if temp_path and os.path.exists(temp_path):
            os.remove(temp_path)


@dp.message(Command("contacts"))
async def on_contacts(m: Message):
    lang = get_lang(m.chat.id)
    if not is_owner(m.from_user.id):
        await m.answer(t("not_owner", lang))
        return
    rows = db.execute(
        "SELECT DISTINCT chat_id, sender FROM msgs WHERE conn_id IN "
        "(SELECT conn_id FROM owners WHERE owner_id=?)",
        (m.from_user.id,),
    ).fetchall()
    if not rows:
        await m.answer(t("no_contacts", lang))
        return
    lines = "\n".join(f"{html.escape(sender)} — ID: {chat_id}" for chat_id, sender in rows)
    await m.answer(t("contacts_list", lang).format(list=lines))


@dp.message(Command("history"))
async def on_history(m: Message):
    lang = get_lang(m.chat.id)
    if not is_owner(m.from_user.id):
        await m.answer(t("not_owner", lang))
        return
    parts = m.text.split(maxsplit=1)
    if len(parts) < 2:
        await m.answer(t("history_usage", lang))
        return
    try:
        target_chat_id = int(parts[1].strip())
    except ValueError:
        await m.answer(t("history_usage", lang))
        return

    rows = db.execute(
        "SELECT msg_id, sender, text, mtype, file_id FROM msgs "
        "WHERE chat_id=? AND conn_id IN (SELECT conn_id FROM owners WHERE owner_id=?) "
        "ORDER BY msg_id",
        (target_chat_id, m.from_user.id),
    ).fetchall()
    if not rows:
        await m.answer(t("no_history", lang))
        return

    await m.answer(t("history_start", lang).format(count=len(rows)))
    for msg_id, sender, text, mtype, file_id in rows:
        caption = sender
        if text:
            caption += f"\n{text}"
        if mtype and file_id:
            try:
                await send_media(m.chat.id, mtype, file_id, caption)
            except Exception:
                # file_id мог устареть (Telegram хранит их не вечно) — просто
                # присылаем текст, чтобы не прерывать выгрузку остальной истории
                await m.answer(caption)
        elif text:
            await m.answer(caption)


@dp.message(Command("search"))
async def on_search(m: Message):
    lang = get_lang(m.chat.id)
    if not is_owner(m.from_user.id):
        await m.answer(t("not_owner", lang))
        return
    parts = m.text.split(maxsplit=1)
    if len(parts) < 2 or not parts[1].strip():
        await m.answer(t("search_usage", lang))
        return
    query = parts[1].strip()

    rows = db.execute(
        "SELECT sender, chat_id, text FROM msgs "
        "WHERE text LIKE ? AND conn_id IN (SELECT conn_id FROM owners WHERE owner_id=?) "
        "ORDER BY chat_id, msg_id",
        (f"%{query}%", m.from_user.id),
    ).fetchall()
    if not rows:
        await m.answer(t("no_search_results", lang).format(query=html.escape(query)))
        return

    await m.answer(t("search_start", lang).format(count=len(rows), query=html.escape(query)))
    # Объединяем в сообщения по несколько строк, чтобы не заспамить чат
    chunk = ""
    for sender, chat_id, text in rows:
        row_text = t("search_row", lang).format(
            sender=html.escape(sender), chat_id=chat_id, text=html.escape(text)
        )
        if len(chunk) + len(row_text) > 3500:
            await m.answer(chunk)
            chunk = ""
        chunk += row_text + "\n\n"
    if chunk:
        await m.answer(chunk)


@dp.message(Command("stats"))
async def on_stats(m: Message):
    lang = get_lang(m.chat.id)
    if not is_owner(m.from_user.id):
        await m.answer(t("not_owner", lang))
        return

    parts = m.text.split(maxsplit=1)
    target_chat_id = None
    if len(parts) == 2:
        try:
            target_chat_id = int(parts[1].strip())
        except ValueError:
            target_chat_id = None  # игнорируем мусор в аргументе, показываем по всем чатам

    base_where = "conn_id IN (SELECT conn_id FROM owners WHERE owner_id=?)"
    params = [m.from_user.id]
    if target_chat_id is not None:
        base_where += " AND chat_id=?"
        params.append(target_chat_id)

    rows = db.execute(
        f"""SELECT sender,
                   SUM(CASE WHEN event_type='message' THEN 1 ELSE 0 END) AS messages,
                   SUM(CASE WHEN event_type='edited' THEN 1 ELSE 0 END) AS edited,
                   SUM(CASE WHEN event_type='deleted' THEN 1 ELSE 0 END) AS deleted
            FROM events
            WHERE {base_where}
            GROUP BY sender
            ORDER BY messages DESC""",
        params,
    ).fetchall()

    if not rows:
        await m.answer(t("no_stats", lang))
        return

    scope = t("stats_scope_chat", lang).format(chat_id=target_chat_id) if target_chat_id is not None else ""
    text = t("stats_title", lang).format(scope=scope)
    for sender, messages, edited, deleted in rows:
        text += t("stats_row", lang).format(
            sender=html.escape(sender), messages=messages, edited=edited, deleted=deleted
        )
    await m.answer(text)


LOAD_TEST_LOCK = asyncio.Lock()


@dp.message(Command("loadtest"))
async def run_owner_load_test(m: Message):
    """Небольшой контролируемый тест SQLite на рабочем экземпляре."""
    if not is_owner(m.from_user.id):
        return await m.answer("⛔ Нагрузочный тест доступен только владельцу.")
    if LOAD_TEST_LOCK.locked():
        return await m.answer("⏳ Нагрузочный тест уже выполняется.")
    async with LOAD_TEST_LOCK:
        status = await m.answer(
            "🧪 <b>Тест нагрузки запущен</b>\n"
            "Проверяю SQLite на 10, 25 и 50 параллельных задачах. "
            "Тестовые сообщения пользователям не отправляются.",
            parse_mode="HTML",
        )
        run_id = f"load-{m.from_user.id}-{time.time_ns()}"
        results = []
        try:
            def setup_probe():
                conn = sqlite3.connect(DB_PATH, timeout=10.0)
                try:
                    conn.execute("PRAGMA busy_timeout=10000")
                    conn.execute("""CREATE TABLE IF NOT EXISTS load_test_probe (
                        run_id TEXT NOT NULL, worker INTEGER NOT NULL,
                        iteration INTEGER NOT NULL, created_at REAL NOT NULL
                    )""")
                    conn.commit()
                finally:
                    conn.close()

            await asyncio.to_thread(setup_probe)

            async def worker_task(worker_id: int, rounds: int = 8):
                def work():
                    conn = sqlite3.connect(DB_PATH, timeout=10.0)
                    try:
                        conn.execute("PRAGMA busy_timeout=10000")
                        for iteration in range(rounds):
                            conn.execute(
                                "INSERT INTO load_test_probe(run_id,worker,iteration,created_at) VALUES(?,?,?,?)",
                                (run_id, worker_id, iteration, time.time()),
                            )
                            conn.execute("SELECT COUNT(*) FROM msgs").fetchone()
                            conn.execute("SELECT COUNT(*) FROM events").fetchone()
                            conn.commit()
                    finally:
                        conn.close()
                await asyncio.to_thread(work)

            for concurrency in (10, 25, 50):
                started = time.perf_counter()
                await asyncio.gather(*(worker_task(i) for i in range(concurrency)))
                elapsed = time.perf_counter() - started
                results.append((concurrency, concurrency * 8, elapsed,
                                (concurrency * 8) / elapsed if elapsed else 0))

            cleanup = sqlite3.connect(DB_PATH, timeout=10.0)
            try:
                cleanup.execute("DELETE FROM load_test_probe WHERE run_id=?", (run_id,))
                cleanup.commit()
            finally:
                cleanup.close()

            lines = [
                "✅ <b>Нагрузочный тест SQLite завершён</b>", "",
                "Параллельные задачи | Операции | Время | Опер./с",
            ]
            for concurrency, operations, elapsed, rate in results:
                lines.append(f"{concurrency} | {operations} | {elapsed:.2f} с | {rate:.1f}")
            lines += [
                "",
                "Проверялись реальные чтения таблиц msgs/events и временные записи с последующей очисткой.",
                "Это тест базы данных, а не массовая отправка Telegram-сообщений.",
            ]
            await status.edit_text("\n".join(lines), parse_mode="HTML")
        except Exception as exc:
            try:
                cleanup = sqlite3.connect(DB_PATH, timeout=10.0)
                cleanup.execute("DELETE FROM load_test_probe WHERE run_id=?", (run_id,))
                cleanup.commit()
                cleanup.close()
            except Exception:
                pass
            logging.exception("Owner load test failed")
            await status.edit_text(
                "❌ Тест остановлен из-за ошибки: " + html.escape(clean_error(exc)),
                parse_mode="HTML",
            )


TG_MESSAGE_TEST_LOCK = asyncio.Lock()


@dp.message(Command("tgloadtest"))
async def run_owner_telegram_message_test(m: Message):
    """Отправляет ровно 10 тестовых сообщений только в личный чат владельца."""
    if not is_owner(m.from_user.id):
        return await m.answer("⛔ Тест отправки доступен только владельцу.")
    if m.chat.type != "private":
        return await m.answer("Открой личный чат с ботом и запусти /tgloadtest там.")
    if TG_MESSAGE_TEST_LOCK.locked():
        return await m.answer("⏳ Тест отправки уже выполняется.")
    async with TG_MESSAGE_TEST_LOCK:
        status = await m.answer(
            "🧪 Начинаю тест Telegram API: ровно 10 сообщений будут отправлены "
            "только в этот личный чат. Другие пользователи не затрагиваются."
        )
        sent = 0
        errors = []
        started = time.perf_counter()
        for index in range(1, 11):
            try:
                await bot.send_message(
                    m.chat.id,
                    f"🧪 ТЕСТОВОЕ СООБЩЕНИЕ {index}/10\nПроверка отправки Telegram API."
                )
                sent += 1
            except Exception as exc:
                errors.append(f"{index}: {clean_error(exc)}")
                logging.exception("Telegram message load test failed at message %s", index)
                break
            if index < 10:
                await asyncio.sleep(0.8)
        elapsed = time.perf_counter() - started
        report = (
            "✅ <b>Тест Telegram API завершён</b>\n"
            f"Успешно отправлено: <b>{sent}/10</b>\n"
            f"Ошибок: <b>{len(errors)}</b>\n"
            f"Время: <b>{elapsed:.2f} с</b>\n"
            "Получатель: только личный чат владельца."
        )
        if errors:
            report += "\n\nОшибка: " + html.escape(errors[-1])
        await status.edit_text(report, parse_mode="HTML")


MEDIA_LOAD_TEST_LOCK = asyncio.Lock()

@dp.message(Command("medialoadtest"))
async def run_owner_media_download_test(m: Message):
    """Owner-only bounded concurrency test: /medialoadtest 2|5|10, 360p."""
    if not m.from_user or not is_owner(m.from_user.id):
        return await m.answer("⛔ Тест скачивания доступен только владельцу.")
    if m.chat.type != "private":
        return await m.answer("Открой личный чат с ботом и запусти /medialoadtest там.")

    parts = (m.text or "").split()
    try:
        concurrency = int(parts[1]) if len(parts) > 1 else 2
    except ValueError:
        concurrency = 0
    if concurrency not in (2, 5, 10):
        return await m.answer("Укажи число 2, 5 или 10: /medialoadtest 5")
    if MEDIA_LOAD_TEST_LOCK.locked():
        return await m.answer("⏳ Тест скачивания уже выполняется.")

    url = "https://youtu.be/qTwWtim9RiM"
    timeout_seconds = 240
    async with MEDIA_LOAD_TEST_LOCK:
        status = await m.answer(
            f"🧪 <b>Тест YouTube: {concurrency} одновременных загрузок</b>\n"
            "Качество не выше 360p. Лимит: 240 секунд.\n"
            "Файлы не отправляются в чат.",
            parse_mode="HTML",
        )
        tasks = [
            asyncio.create_task(download_media(url, quality_height=360))
            for _ in range(concurrency)
        ]
        results = []
        started = time.perf_counter()
        try:
            results = await asyncio.wait_for(
                asyncio.gather(*tasks, return_exceptions=True),
                timeout=timeout_seconds,
            )
            elapsed = time.perf_counter() - started
            successes = 0
            errors = []
            total_bytes = 0
            for index, result in enumerate(results, start=1):
                if isinstance(result, BaseException):
                    errors.append(f"Загрузка {index}: {clean_error(result)}")
                    continue
                files, _meta = result
                successes += 1
                total_bytes += sum(
                    os.path.getsize(path)
                    for path in files if os.path.isfile(path)
                )
            report = (
                ("✅" if successes == concurrency else "⚠️")
                + " <b>Тест YouTube завершён</b>\n"
                f"Одновременных загрузок: <b>{concurrency}</b>\n"
                "Максимальное качество: <b>360p</b>\n"
                f"Успешно: <b>{successes}/{concurrency}</b>\n"
                f"Общий размер: <b>{total_bytes / (1024 * 1024):.1f} МБ</b>\n"
                f"Общее время: <b>{elapsed:.1f} с</b>\n"
                f"Средний размер на загрузку: <b>{(total_bytes / max(successes, 1)) / (1024 * 1024):.1f} МБ</b>\n"
                + ("Ошибки:\n" + "\n".join(html.escape(e) for e in errors) if errors else "Ошибок: <b>0</b>") +
                "\nФайлы удалены после проверки; отправка через Telegram не тестировалась."
            )
            await status.edit_text(report, parse_mode="HTML")
        except asyncio.TimeoutError:
            for task in tasks:
                if not task.done():
                    task.cancel()
            await asyncio.gather(*tasks, return_exceptions=True)
            await status.edit_text(
                f"⏱ <b>Тест остановлен по лимиту {timeout_seconds} секунд.</b>\n"
                "Загрузки не завершились вовремя. Не запускай тест повторно, пока не проверим состояние сервера.",
                parse_mode="HTML",
            )
        except Exception as exc:
            logging.exception("Media download concurrency test failed")
            await status.edit_text(
                "❌ <b>Тест YouTube не пройден</b>\n" + html.escape(clean_error(exc)),
                parse_mode="HTML",
            )
        finally:
            for result in results:
                if isinstance(result, tuple) and len(result) == 2:
                    files, _meta = result
                    for path in files:
                        shutil.rmtree(os.path.dirname(path), ignore_errors=True)


@dp.message(Command("featurestats"))
async def feature_user_stats(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    parts = (m.text or "").split(maxsplit=1)
    if len(parts) != 2 or not parts[1].strip().isdigit():
        return await m.answer("Использование: /featurestats USER_ID")
    uid = int(parts[1].strip())
    profile = db.execute(
        """SELECT COALESCE(p.first_name, bc.first_name, ''),
                  COALESCE(p.username, bc.username, '')
           FROM (SELECT ? AS user_id) x
           LEFT JOIN user_profiles p ON p.user_id=x.user_id
           LEFT JOIN business_contacts bc ON bc.user_id=x.user_id""", (uid,)
    ).fetchone()
    counts = dict(db.execute(
        "SELECT feature, uses FROM user_feature_usage WHERE user_id=?", (uid,)
    ).fetchall())
    labels = {
        "youtube_video": "Видео YouTube",
        "instagram_video": "Видео Instagram",
        "mp3_download": "MP3 по ссылке/кнопке",
        "music_search": "Поиск музыки",
        "music_search_download": "Скачивание найденной музыки",
    }
    name, username = profile or ("", "")
    display = "@" + username if username else (name or "Без имени")
    lines = ["👤 Статистика функций пользователя", f"Пользователь: {html.escape(display)}",
             f"Telegram ID: <code>{uid}</code>", ""]
    for key, label in labels.items():
        lines.append(f"• {label}: {counts.get(key, 0)}")
    lines.append(f"\nВсего использований: {sum(counts.values())}")
    await m.answer("\n".join(lines), parse_mode="HTML")


@dp.message(Command("users"))
async def admin_users(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")

    today = time.strftime("%Y-%m-%d", time.gmtime())
    rows = db.execute(
        """SELECT p.user_id, p.first_name, p.username,
                  COALESCE(l.plan, 'Unlimited'), COALESCE(l.daily_limit, -1),
                  COALESCE(l.blocked, 0), COALESCE(l.allow_mp3, 1),
                  COALESCE(u.downloads, 0)
           FROM user_profiles p
           LEFT JOIN user_limits l ON l.user_id=p.user_id
           LEFT JOIN user_usage u ON u.user_id=p.user_id AND u.day=?
           WHERE p.started=1
           ORDER BY p.registered_at DESC LIMIT 100""",
        (today,),
    ).fetchall()

    if not rows:
        return await m.answer(
            "👥 Пользователи\n\n"
            "Пока никто не зарегистрировался. Пользователь появится после /start.",
            parse_mode="HTML",
        )

    lines = ["👥 Пользователи бота", f"Всего в списке: {len(rows)}", ""]
    for uid, name, username, plan, limit, blocked, mp3, used in rows:
        display = f"@{html.escape(username)}" if username else html.escape(name or "Без имени")
        limit_text = "∞" if limit < 0 else str(limit)
        status = "🔴 Заблокирован" if blocked else "🟢 Активен"
        lines.extend([
            f"👤 {display}",
            f"   <code>ID: {uid}</code>",
            f"   💎 Тариф: {html.escape(plan)}",
            f"   📥 Скачивания: {used}/{limit_text} сегодня",
            f"   🎵 MP3: {'Включён' if mp3 else 'Выключен'}",
            f"   Статус: {status}",
            "",
        ])

    lines.extend([
        "⚙️ Команды управления",
        "<code>/plan ID free</code> — Free (5/день)",
        "<code>/plan ID premium</code> — Premium (50/день)",
        "<code>/plan ID vip</code> — VIP (200/день)",
        "<code>/unlimited ID</code> — безлимит",
        "<code>/limit ID ЧИСЛО</code> — свой лимит",
        "<code>/ban ID</code> — заблокировать",
        "<code>/unban ID</code> — разблокировать",
    ])
    await m.answer("\n".join(lines), parse_mode="HTML")
@dp.message(Command("limit"))
async def admin_limit(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    parts = (m.text or "").split()
    if len(parts) != 3:
        return await m.answer("Использование: /limit USER_ID КОЛИЧЕСТВО\nПример: /limit 123456789 10\nДля безлимита: /limit 123456789 -1")
    try:
        user_id, amount = int(parts[1]), int(parts[2])
        if amount < -1:
            raise ValueError
    except ValueError:
        return await m.answer("ID и лимит должны быть числами. Лимит: -1 или больше.")
    db.execute(
        """INSERT INTO user_limits(user_id, plan, daily_limit, blocked, allow_mp3)
           VALUES (?, 'Custom', ?, 0, 1)
           ON CONFLICT(user_id) DO UPDATE SET plan='Custom', daily_limit=excluded.daily_limit""",
        (user_id, amount),
    )
    db.commit()
    await m.answer(f"✅ Для {user_id} установлен лимит: {'безлимит' if amount == -1 else str(amount) + ' скачиваний в день'}.")


@dp.message(Command("plan"))
async def admin_plan(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    parts = (m.text or "").split()
    plans = {"free": ("Free", 5), "premium": ("Premium", 50), "vip": ("VIP", 200)}
    if len(parts) not in (3, 4) or parts[2].lower() not in plans:
        return await m.answer("Использование: /plan USER_ID free|premium|vip [ДНЕЙ]")
    try:
        user_id = int(parts[1])
        days = int(parts[3]) if len(parts) == 4 else 0
        if days < 0:
            raise ValueError
    except ValueError:
        return await m.answer("Неверный Telegram ID.")
    plan, amount = plans[parts[2].lower()]
    expiry = int(time.time()) + days * 86400 if days else None
    db.execute(
        """INSERT INTO user_limits(user_id, plan, daily_limit, blocked, allow_mp3, subscription_until)
           VALUES (?, ?, ?, 0, 1, ?)
           ON CONFLICT(user_id) DO UPDATE SET plan=excluded.plan,
             daily_limit=excluded.daily_limit, subscription_until=excluded.subscription_until""",
        (user_id, plan, amount, expiry),
    )
    db.commit()
    audit("set_plan", user_id, f"{plan}; days={days or 'unlimited'}")
    await m.answer(f"✅ Пользователю {user_id} назначен тариф {plan}: {amount}/день; срок: {days if days else 'без срока'}.")


@dp.message(Command("unlimited"))
async def admin_unlimited(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    parts = (m.text or "").split()
    if len(parts) != 2 or not parts[1].isdigit():
        return await m.answer("Использование: /unlimited USER_ID")
    user_id = int(parts[1])
    db.execute(
        """INSERT INTO user_limits(user_id, plan, daily_limit, blocked, allow_mp3)
           VALUES (?, 'Unlimited', -1, 0, 1)
           ON CONFLICT(user_id) DO UPDATE SET plan='Unlimited', daily_limit=-1""",
        (user_id,),
    )
    db.commit()
    audit("set_unlimited", user_id)
    await m.answer(f"✅ Для {user_id} установлен безлимитный тариф.")


@dp.message(Command("ban"))
async def admin_ban(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    parts = (m.text or "").split()
    if len(parts) != 2 or not parts[1].isdigit():
        return await m.answer("Использование: /ban USER_ID")
    user_id = int(parts[1])
    user_limit_row(user_id)
    db.execute("UPDATE user_limits SET blocked=1 WHERE user_id=?", (user_id,))
    db.commit()
    audit("ban", user_id)
    await m.answer(f"🚫 Пользователь {user_id} заблокирован.")


@dp.message(Command("unban"))
async def admin_unban(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    parts = (m.text or "").split()
    if len(parts) != 2 or not parts[1].isdigit():
        return await m.answer("Использование: /unban USER_ID")
    user_id = int(parts[1])
    user_limit_row(user_id)
    db.execute("UPDATE user_limits SET blocked=0 WHERE user_id=?", (user_id,))
    db.commit()
    audit("unban", user_id)
    await m.answer(f"✅ Пользователь {user_id} разблокирован.")



@dp.message(Command("broadcast"))
async def admin_broadcast(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    text = (m.text or "").partition(" ")[2].strip()
    if not text:
        return await m.answer("Использование: /broadcast Текст сообщения")
    ids = [r[0] for r in db.execute("SELECT user_id FROM user_profiles WHERE started=1").fetchall()]
    sent = failed = 0
    status = await m.answer(f"📣 Начинаю рассылку: {len(ids)} получателей.")
    for uid in ids:
        try:
            await bot.send_message(uid, text)
            sent += 1
        except Exception as e:
            failed += 1
            record_error("broadcast", e)
        await asyncio.sleep(0.05)
    audit("broadcast", None, f"sent={sent}; failed={failed}")
    await status.edit_text(f"📣 Рассылка завершена.\n✅ Доставлено: {sent}\n⚠️ Не доставлено: {failed}")

@dp.message(Command("searchuser"))
async def admin_search_user(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    q = (m.text or "").partition(" ")[2].strip()
    if not q:
        return await m.answer("Использование: /searchuser имя | ID | username")
    uid = find_profile_id(q)
    if uid:
        profile = db.execute(
            "SELECT first_name,username FROM user_profiles WHERE user_id=?", (uid,)
        ).fetchone()
        if profile:
            name, username = profile
        else:
            msgrow = db.execute(
                "SELECT sender FROM msgs WHERE COALESCE(sender_id,chat_id)=? ORDER BY created_at DESC LIMIT 1",
                (uid,),
            ).fetchone()
            name, username = (msgrow[0] if msgrow else "Business-контакт"), ""
        rows = [(uid, name, username)]
    else:
        rows = db.execute(
            """SELECT user_id, first_name, username FROM user_profiles
               WHERE lower(username)=lower(?) OR first_name LIKE ?
               ORDER BY last_active_at DESC LIMIT 20""",
            (q.lstrip("@"), f"%{q}%"),
        ).fetchall()
        if not rows and not q.startswith("@"):
            rows = db.execute(
                """SELECT COALESCE(sender_id,chat_id), MAX(sender), ''
                   FROM msgs WHERE sender LIKE ? GROUP BY COALESCE(sender_id,chat_id)
                   ORDER BY MAX(created_at) DESC LIMIT 20""",
                (f"%{q}%",),
            ).fetchall()
    if not rows:
        return await m.answer("Ничего не найдено. Если это username, пользователь должен хотя бы раз написать в Business-чат после обновления бота.")
    text = ["🔎 Результаты поиска"]
    for uid, name, username in rows:
        label = f"@{username}" if username else (name or "Без имени")
        text.append(f"• {html.escape(label)} — <code>{uid}</code>  /user {uid}")
    await m.answer("\n".join(text), parse_mode="HTML")

@dp.message(Command("user"))
async def admin_user_card(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    q = (m.text or "").partition(" ")[2].strip()
    uid = find_profile_id(q) if q else None
    if not uid:
        return await m.answer("Использование: /user ID или /user username")
    # Восстанавливаем карточку даже для контактов, которые есть только в Business-истории.
    profile = db.execute(
        "SELECT first_name,username,registered_at,last_active_at FROM user_profiles WHERE user_id=?",
        (uid,),
    ).fetchone()
    if not profile:
        msgrow = db.execute(
            """SELECT sender, MIN(created_at), MAX(created_at)
               FROM msgs WHERE COALESCE(sender_id,chat_id)=?""", (uid,)
        ).fetchone()
        if not msgrow or not msgrow[0]:
            return await m.answer("Пользователь не найден в CRM и истории Business.")
        name, first_seen, last_seen = msgrow
        profile = (name, "", first_seen or 0, last_seen or 0)
    row = db.execute(
        """SELECT ?, ?, ?, ?,
                  COALESCE(l.plan,'Unlimited'),COALESCE(l.daily_limit,-1),
                  COALESCE(l.blocked,0),l.subscription_until,
                  COALESCE((SELECT SUM(downloads) FROM user_usage u WHERE u.user_id=?),0)
           FROM user_limits l WHERE l.user_id=?
           UNION ALL
           SELECT ?, ?, ?, ?, 'Unlimited', -1, 0, NULL, 0
           WHERE NOT EXISTS (SELECT 1 FROM user_limits WHERE user_id=?)
           LIMIT 1""",
        (*profile, uid, uid, *profile, uid),
    ).fetchone()
    if not row:
        return await m.answer("Пользователь не найден.")
    name, username, joined, active, plan, limit, blocked, expiry, downloads = row
    messages = db.execute("SELECT COUNT(*) FROM msgs WHERE sender_id=? OR chat_id=?", (uid, uid)).fetchone()[0]
    recent_downloads = db.execute(
        "SELECT service,created_at FROM download_history WHERE user_id=? ORDER BY id DESC LIMIT 5",
        (uid,),
    ).fetchall()
    label = f"@{username}" if username else name or "Без имени"
    body = (
        f"👤 Карточка пользователя\n\n"
        f"Имя: {html.escape(label)}\nID: <code>{uid}</code>\n"
        f"Тариф: {html.escape(plan)}\n"
        f"Лимит: {'∞' if limit < 0 else limit}\n"
        f"Подписка до: {fmt_date(expiry) if expiry else 'без срока'}\n"
        f"Статус: {'🔴 Заблокирован' if blocked else '🟢 Активен'}\n"
        f"Всего скачиваний: {downloads}\n"
        f"Сообщений в Business-истории: {messages}\n"
        f"Первое обращение: {fmt_date(joined)}\nПоследняя активность: {fmt_date(active)}\n\n"
        f"/userhistory {uid} — история"
    )
    await m.answer(body, parse_mode="HTML")

@dp.message(Command("userhistory"))
async def admin_user_history(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    parts = (m.text or "").split()
    if len(parts) != 2 or not parts[1].isdigit():
        return await m.answer("Использование: /userhistory USER_ID")
    uid = int(parts[1])
    rows = db.execute(
        """SELECT sender,text,mtype,created_at FROM msgs
           WHERE sender_id=? ORDER BY created_at DESC LIMIT 30""", (uid,)
    ).fetchall()
    if not rows:
        return await m.answer("Сохранённой истории этого пользователя пока нет.")
    lines = [f"🗂 Последние сообщения пользователя {uid}"]
    for sender, text, mtype, ts in reversed(rows):
        lines.append(f"• {html.escape(sender or '')}: {html.escape((text or '['+(mtype or 'медиа')+']')[:350])}")
    await m.answer("\n".join(lines), parse_mode="HTML")

@dp.message(Command("popular"))
async def admin_popular(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    rows = db.execute("SELECT service,requests,successes,failures FROM service_stats ORDER BY requests DESC").fetchall()
    if not rows:
        return await m.answer("Статистика сервисов пока пуста.")
    lines = ["📊 Популярные сервисы"]
    for service, requests, successes, failures in rows:
        lines.append(f"• {html.escape(service)}: {requests} запросов, ✅ {successes}, ❌ {failures}")
    await m.answer("\n".join(lines), parse_mode="HTML")

@dp.message(Command("errors"))
async def admin_errors(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    rows = db.execute("SELECT source,details,ts FROM bot_errors ORDER BY id DESC LIMIT 15").fetchall()
    if not rows:
        return await m.answer("Ошибок пока нет.")
    lines = ["⚠️ Последние ошибки"]
    for source, details, ts in rows:
        lines.append(f"• {fmt_date(ts)} [{html.escape(source or '')}] {html.escape((details or '')[:250])}")
    await m.answer("\n".join(lines), parse_mode="HTML")

@dp.message(Command("audit"))
async def admin_audit_log(m: Message):
    if not is_admin(m.from_user.id):
        return await m.answer("⛔ Доступ запрещён.")
    rows = db.execute("SELECT action,target_id,details,ts FROM admin_audit ORDER BY id DESC LIMIT 20").fetchall()
    if not rows:
        return await m.answer("Журнал действий пока пуст.")
    lines = ["🧾 Журнал администратора"]
    for action, target, details, ts in rows:
        lines.append(f"• {fmt_date(ts)} — {html.escape(action)} {target or ''} {html.escape(details or '')}")
    await m.answer("\n".join(lines), parse_mode="HTML")

async def on_mp3(m: Message):
    register_user(m.from_user)
    if not setting("mp3"):
        return await m.answer("Функция MP3 отключена владельцем.")
    access_error = user_access_error(m.from_user.id, "mp3")
    if access_error:
        return await m.answer(access_error)
    lang = get_lang(m.chat.id)
    parts = m.text.split(maxsplit=1)
    if len(parts) < 2:
        await m.answer(t("mp3_usage", lang))
        return
    query_or_url = parts[1].strip()
    status = await m.answer("🔎 Определяю источник музыки…")

    # Spotify и текстовый запрос переводим в общий поиск YouTube/SoundCloud
    # с выбором результата; поддерживаемые ссылки скачиваем напрямую.
    try:
        if SPOTIFY_RE.search(query_or_url):
            query = await spotify_track_title(query_or_url)
            if not query:
                await status.edit_text(t("mp3_spotify_not_found", lang))
                return
            items = await search_music_candidates(query, 0)
            if not items:
                await status.edit_text("Не нашёл подходящий трек. Попробуйте отправить название исполнителя и песни.")
                return
            record_feature_usage("music_search", m.from_user.id)
            PENDING_MUSIC_SEARCHES[m.chat.id] = {
                "user_id": m.from_user.id, "query": query, "page": 0, "items": items,
            }
            await status.edit_text(
                music_results_text(query, items, 0),
                parse_mode="HTML",
                reply_markup=music_results_keyboard(m.chat.id, 0, len(items)),
                disable_web_page_preview=True,
            )
            return
        if not ANY_LINK_RE.search(query_or_url):
            query = query_or_url
            if len(query) > 120:
                await status.edit_text("Слишком длинный запрос. Напишите название песни или исполнителя короче.")
                return
            items = await search_music_candidates(query, 0)
            if not items or not music_query_matches_results(query, items):
                await status.edit_text("Музыки нет.")
                return
            record_feature_usage("music_search", m.from_user.id)
            PENDING_MUSIC_SEARCHES[m.chat.id] = {
                "user_id": m.from_user.id, "query": query, "page": 0, "items": items,
            }
            await status.edit_text(
                music_results_text(query, items, 0),
                parse_mode="HTML",
                reply_markup=music_results_keyboard(m.chat.id, 0, len(items)),
                disable_web_page_preview=True,
            )
            return
        if DIRECT_AUDIO_RE.search(query_or_url):
            path, meta = await download_audio(query_or_url)
        else:
            await status.edit_text("Эту ссылку не поддерживаю. Отправьте YouTube, YouTube Music, SoundCloud или Spotify.")
            return
    except Exception as e:
        record_service("MP3", False)
        record_error("mp3", e)
        await status.edit_text(friendly_download_error(e, query_or_url))
        return

    record_service("MP3", True)
    try:
        await m.answer_audio(
            FSInputFile(path),
            title=meta.get("title") or None,
            performer=meta.get("author") or None,
        )
        record_feature_usage("mp3_download", m.from_user.id)
        if OWNER_ID is None or m.from_user.id != OWNER_ID:
            record_user_download(m.from_user.id, service="MP3")
    finally:
        shutil.rmtree(os.path.dirname(path), ignore_errors=True)
    await status.delete()


@dp.callback_query(F.data.startswith("dlskip:"))
async def on_download_skip(c: CallbackQuery):
    key = c.data.split(":", 1)[1]
    item = PENDING_DOWNLOADS.get(key)
    allowed_user_id = item.get("allowed_user_id", item.get("user_id")) if item else None
    if not item or allowed_user_id != c.from_user.id:
        return await c.answer("Запрос устарел.", show_alert=True)
    PENDING_DOWNLOADS.pop(key, None)
    await c.answer("Хорошо")
    await c.message.edit_text("Загрузка завершена. Аудио не запрашивали.")


@dp.callback_query(F.data.startswith("dlq:"))
async def on_download_choice(c: CallbackQuery):
    parts = c.data.split(":")
    if len(parts) != 4:
        return await c.answer("Запрос устарел", show_alert=True)
    _, key, mode, value = parts
    item = PENDING_DOWNLOADS.get(key)
    allowed_user_id = item.get("allowed_user_id", item.get("user_id")) if item else None
    if not item or allowed_user_id != c.from_user.id:
        return await c.answer("Запрос устарел. Отправьте ссылку ещё раз.", show_alert=True)
    PENDING_DOWNLOADS.pop(key, None)
    url = item["url"]
    lang = get_lang(c.message.chat.id)
    await c.answer("Начинаю загрузку")
    await c.message.edit_text("⏳ Загружаю аудио..." if mode == "a" else "⏳ Загружаю выбранный вариант...")
    try:
        if mode == "a":
            path = None
            try:
                path, meta = await download_audio(url)
                await bot.send_audio(c.message.chat.id, FSInputFile(path),
                                     title=meta.get("title") or None,
                                     performer=meta.get("author") or None,
                                     caption=f"🎵 MP3 • {item.get('service', 'YouTube')}")
            finally:
                if path:
                    shutil.rmtree(os.path.dirname(path), ignore_errors=True)
            service = item.get("service", "YouTube") + " MP3"
            record_feature_usage("mp3_download", item.get("stats_user_id", c.from_user.id))
        else:
            height = int(value)
            files, meta = await download_media(url, quality_height=height)
            caption = build_meta_caption(meta, lang)
            for i, path in enumerate(files):
                try:
                    await send_downloaded_file(c.message, path, caption if i == 0 else None, instagram=bool(INSTAGRAM_RE.search(url)))
                finally:
                    shutil.rmtree(os.path.dirname(path), ignore_errors=True)
            service = f"YouTube {height}p"
            record_feature_usage("youtube_video", item.get("stats_user_id", c.from_user.id))
        record_service(service, True)
        stats_user_id = item.get("stats_user_id", c.from_user.id)
        if OWNER_ID is None or stats_user_id != OWNER_ID:
            record_user_download(stats_user_id, service=service)
        await c.message.delete()
    except Exception as e:
        record_service(item.get("service", "YouTube") + (" MP3" if mode == "a" else " choice"), False)
        record_error("download_choice", e)
        await c.message.edit_text("Не удалось скачать выбранный вариант. Возможно, он недоступен или файл превышает лимит отправки.")


@dp.message(lambda m: m.text and SPOTIFY_RE.search(m.text))
async def on_spotify_music_link(m: Message):
    """Spotify URL автоматически превращается в запрос музыкального поиска."""
    register_user(m.from_user)
    if m.chat.type != "private":
        return
    if not setting("mp3"):
        return await m.answer("Поиск музыки временно отключён администратором.")
    access_error = user_access_error(m.from_user.id, "mp3")
    if access_error:
        return await m.answer(access_error)
    url = SPOTIFY_RE.search(m.text).group(0)
    status = await m.answer("🎵 Определяю композицию Spotify…")
    try:
        query = await spotify_track_title(url)
        if not query:
            return await status.edit_text(t("mp3_spotify_not_found", get_lang(m.chat.id)))
        items = await search_music_candidates(query, 0)
        if not items:
            return await status.edit_text("Не удалось найти композицию. Попробуйте отправить название исполнителя и песни.")
        record_feature_usage("music_search", m.from_user.id)
        PENDING_MUSIC_SEARCHES[m.chat.id] = {
            "user_id": m.from_user.id, "query": query, "page": 0, "items": items,
        }
        await status.edit_text(
            music_results_text(query, items, 0),
            parse_mode="HTML",
            reply_markup=music_results_keyboard(m.chat.id, 0, len(items)),
            disable_web_page_preview=True,
        )
    except Exception as exc:
        record_error("spotify_music_search", exc)
        await status.edit_text("Не удалось обработать ссылку Spotify. Попробуйте отправить название трека.")


@dp.message(
    lambda m: m.text and ANY_LINK_RE.search(m.text) and not SOCIAL_RE.search(m.text)
)
async def on_unsupported_link(m: Message):
    register_user(m.from_user)
    lang = get_lang(m.chat.id)
    await m.answer(t("unsupported_link", lang))


@dp.message(lambda m: m.text and SOCIAL_RE.search(m.text))
async def on_social_link(m: Message):
    register_user(m.from_user)
    if not setting("media"):
        return
    access_error = user_access_error(m.from_user.id, "media")
    if access_error:
        return await m.answer(access_error)
    lang = get_lang(m.chat.id)
    url = SOCIAL_RE.search(m.text).group(0)
    service = next((name for name, pattern in [
        ("Instagram", INSTAGRAM_RE), ("TikTok", TIKTOK_RE), ("YouTube", YOUTUBE_RE),
        ("Pinterest", PINTEREST_RE), ("Threads", THREADS_RE), ("X/Twitter", TWITTER_RE), ("VK", VK_RE)
    ] if pattern.search(url)), "Other")
    platform_setting = {
        "YouTube": "platform_youtube", "Instagram": "platform_instagram",
        "TikTok": "platform_tiktok", "Pinterest": "platform_pinterest",
        "Threads": "platform_threads", "X/Twitter": "platform_twitter",
        "VK": "platform_vk",
    }.get(service)
    if platform_setting and not setting(platform_setting):
        return await m.answer(f"Загрузка с платформы {service} временно отключена администратором.")
    if YOUTUBE_RE.search(url):
        try:
            heights = await available_youtube_qualities(url)
            cap = int(setting_value("youtube_quality_cap", "0"))
            if cap > 0:
                heights = [h for h in heights if h <= cap]
            if heights:
                key = secrets.token_urlsafe(5).replace("-", "").replace("_", "")[:8]
                PENDING_DOWNLOADS[key] = {"url": url, "user_id": m.from_user.id, "stats_user_id": m.from_user.id}
                # Ограничиваем число незавершённых запросов в памяти.
                while len(PENDING_DOWNLOADS) > 500:
                    PENDING_DOWNLOADS.pop(next(iter(PENDING_DOWNLOADS)))
                return await m.answer(
                    "Выберите качество видео или скачайте только аудио:",
                    reply_markup=quality_keyboard(key, heights[:8]),
                )
        except Exception as e:
            record_error("youtube_probe", e)
    status = await m.answer(t("insta_downloading", lang))
    if service != "YouTube":
        files = []
        try:
            files, meta = await download_media(url)
            caption = build_meta_caption(meta, lang)
            for i, path in enumerate(files):
                try:
                    await send_downloaded_file(m, path, caption if i == 0 else None, instagram=bool(INSTAGRAM_RE.search(url)))
                finally:
                    shutil.rmtree(os.path.dirname(path), ignore_errors=True)
            record_service(service, True)
            if service == "Instagram":
                record_feature_usage("instagram_video", m.from_user.id)
            if OWNER_ID is None or m.from_user.id != OWNER_ID:
                record_user_download(m.from_user.id, service=service)
            key = secrets.token_urlsafe(5).replace("-", "").replace("_", "")[:8]
            PENDING_DOWNLOADS[key] = {"url": url, "user_id": m.from_user.id,
                                      "allowed_user_id": m.from_user.id,
                                      "service": service, "stats_user_id": m.from_user.id}
            await m.answer("Нужно ещё аудио в MP3?", reply_markup=InlineKeyboardMarkup(inline_keyboard=[
                [InlineKeyboardButton(text="🎵 Да, отправить аудио", callback_data=f"dlq:{key}:a:0"),
                 InlineKeyboardButton(text="Нет, спасибо", callback_data=f"dlskip:{key}")]
            ]))
        except Exception as e:
            record_service(service, False)
            record_error("download:" + service, e)
            await status.edit_text(t("insta_failed", lang).format(error=clean_error(e)))
            return
        await status.delete()
        return

    try:
        files, meta = await download_media(url)
        record_service(service, True)
    except Exception as e:
        record_service(service, False)
        record_error("download:" + service, e)
        await status.edit_text(t("insta_failed", lang).format(error=clean_error(e)))
        return

    caption = build_meta_caption(meta, lang)
    for i, path in enumerate(files):
        try:
            cap = caption if i == 0 else None
            await send_downloaded_file(m, path, cap, instagram=bool(INSTAGRAM_RE.search(url)))
        finally:
            shutil.rmtree(os.path.dirname(path), ignore_errors=True)
    if service == "YouTube":
        record_feature_usage("youtube_video", m.from_user.id)
    if OWNER_ID is None or m.from_user.id != OWNER_ID:
        record_user_download(m.from_user.id, service=service)
    await status.delete()


async def download_audio_native(url: str) -> tuple[str, dict]:
    """Скачивает исходный MP3/M4A без FFmpeg, если источник отдаёт такой формат."""
    tmp_dir = tempfile.mkdtemp(prefix="audio_native_")
    loop = asyncio.get_running_loop()

    def _run():
        opts = {
            "outtmpl": os.path.join(tmp_dir, "%(id)s.%(ext)s"),
            "quiet": True, "no_warnings": True, "noplaylist": True,
            "socket_timeout": 30, "retries": 3, "fragment_retries": 3,
            "format": "bestaudio[ext=m4a]/bestaudio[ext=mp3]",
        }
        with YoutubeDL(_with_local_cookies(opts)) as ydl:
            info = ydl.extract_info(url, download=True)
            if info and info.get("entries"):
                info = next((entry for entry in info["entries"] if entry), None)
            if not info:
                raise ValueError("Источник не вернул аудиофайл")
            candidate = info.get("filepath") or ydl.prepare_filename(info)
            if not os.path.isfile(candidate):
                files = [os.path.join(tmp_dir, name) for name in os.listdir(tmp_dir)]
                candidate = next((p for p in files if os.path.isfile(p)), "")
            if not candidate or not os.path.isfile(candidate) or os.path.getsize(candidate) == 0:
                raise FileNotFoundError("Аудиофайл не создан")
            if os.path.splitext(candidate)[1].lower() not in (".m4a", ".mp3"):
                raise ValueError("Источник не предоставил совместимый MP3/M4A без конвертации")
            return candidate, {
                "title": info.get("title") or "",
                "author": info.get("uploader") or info.get("artist") or info.get("channel") or "",
            }

    try:
        return await loop.run_in_executor(None, _run)
    except Exception:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        raise


MUSIC_SEARCH_CACHE = {}
MUSIC_SEARCH_CACHE_TTL = 180
MUSIC_SEARCH_CACHE_MAX = 100
AUDIUS_API_BASE = "https://api.audius.co/v1"


async def search_audius_tracks(query: str) -> list[dict]:
    """Ищет только доступные для скачивания треки в официальном Audius API."""
    params = {"query": query, "limit": 10, "only_downloadable": "true"}
    timeout = aiohttp.ClientTimeout(total=15)
    headers = {}
    api_key = os.getenv("AUDIUS_API_KEY")
    if api_key:
        headers["x-api-key"] = api_key
    try:
        async with aiohttp.ClientSession(timeout=timeout, headers=headers) as session:
            async with session.get(f"{AUDIUS_API_BASE}/tracks/search", params=params) as resp:
                resp.raise_for_status()
                payload = await resp.json()
        results = []
        for track in payload.get("data") or []:
            track_id = track.get("id")
            if not track_id or track.get("is_downloadable") is False:
                continue
            user = track.get("user") or {}
            results.append({
                "url": track.get("permalink") or f"https://audius.co/{user.get('handle', 'track')}/{track_id}",
                "track_id": str(track_id),
                "source": "Audius",
                "title": track.get("title") or query,
                "author": user.get("name") or user.get("handle") or "",
                "duration": track.get("duration"),
            })
        return results
    except Exception as exc:
        logging.info("Audius search unavailable: %s", clean_error(exc))
        return []


async def download_audius_track(track_id: str) -> tuple[str, dict]:
    """Скачивает разрешённый к загрузке MP3 через официальный Audius download endpoint."""
    tmp_dir = tempfile.mkdtemp(prefix="audius_")
    path = os.path.join(tmp_dir, f"{track_id}.mp3")
    timeout = aiohttp.ClientTimeout(total=180, connect=20)
    headers = {}
    api_key = os.getenv("AUDIUS_API_KEY")
    if api_key:
        headers["x-api-key"] = api_key
    try:
        async with aiohttp.ClientSession(timeout=timeout, headers=headers) as session:
            async with session.get(
                f"{AUDIUS_API_BASE}/tracks/{track_id}/download",
                allow_redirects=True,
            ) as resp:
                resp.raise_for_status()
                content_type = resp.headers.get("Content-Type", "").lower()
                if "json" in content_type:
                    payload = await resp.json()
                    data = payload.get("data")
                    download_url = data.get("url") if isinstance(data, dict) else data
                    if not download_url:
                        raise ValueError("Audius не вернул ссылку на аудиофайл")
                    async with session.get(download_url, allow_redirects=True) as audio:
                        audio.raise_for_status()
                        with open(path, "wb") as output:
                            async for chunk in audio.content.iter_chunked(256 * 1024):
                                output.write(chunk)
                else:
                    with open(path, "wb") as output:
                        async for chunk in resp.content.iter_chunked(256 * 1024):
                            output.write(chunk)
        if not os.path.isfile(path) or os.path.getsize(path) < 1024:
            raise ValueError("Audius вернул пустой или неполный аудиофайл")
        return path, {"title": "", "author": ""}
    except Exception:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        raise


async def search_archive_audio(query: str) -> list[dict]:
    """Ищет аудиофайлы Internet Archive с явно указанной Creative Commons лицензией."""
    timeout = aiohttp.ClientTimeout(total=18)
    try:
        params = {
            "q": f'mediatype:audio AND (title:"{query}" OR creator:"{query}")',
            "fl[]": ["identifier", "title", "creator"],
            "rows": 8, "page": 1, "output": "json",
        }
        async with aiohttp.ClientSession(timeout=timeout) as session:
            async with session.get("https://archive.org/advancedsearch.php", params=params) as resp:
                resp.raise_for_status()
                payload = await resp.json()
            docs = (payload.get("response") or {}).get("docs") or []

            async def inspect(doc):
                identifier = doc.get("identifier")
                if not identifier:
                    return None
                try:
                    async with session.get(f"https://archive.org/metadata/{identifier}") as resp:
                        resp.raise_for_status()
                        metadata = await resp.json()
                    meta = metadata.get("metadata") or {}
                    license_url = str(meta.get("licenseurl") or meta.get("rights") or "").lower()
                    if "creativecommons.org" not in license_url and "public domain" not in license_url:
                        return None
                    files = metadata.get("files") or []
                    audio = next((f for f in files if str(f.get("name", "")).lower().endswith(".mp3")), None)
                    if not audio:
                        return None
                    filename = audio.get("name")
                    from urllib.parse import quote
                    file_url = f"https://archive.org/download/{identifier}/{quote(filename, safe='/')}"
                    creator = meta.get("creator") or doc.get("creator") or ""
                    if isinstance(creator, list):
                        creator = ", ".join(str(x) for x in creator[:2])
                    return {
                        "url": file_url, "file_url": file_url, "source": "Internet Archive",
                        "title": meta.get("title") or doc.get("title") or query,
                        "author": creator, "duration": None,
                    }
                except Exception as exc:
                    logging.info("Internet Archive item skipped: %s", clean_error(exc))
                    return None

            checked = await asyncio.gather(*(inspect(doc) for doc in docs))
            return [item for item in checked if item]
    except Exception as exc:
        logging.info("Internet Archive search unavailable: %s", clean_error(exc))
        return []


async def search_wikimedia_audio(query: str) -> list[dict]:
    """Ищет аудио в Wikimedia Commons и оставляет файлы с CC или public domain."""
    timeout = aiohttp.ClientTimeout(total=15)
    try:
        params = {
            "action": "query", "format": "json", "generator": "search",
            "gsrsearch": f'filetype:audio {query}', "gsrnamespace": 6,
            "gsrlimit": 10, "prop": "imageinfo", "iiprop": "url|extmetadata",
        }
        async with aiohttp.ClientSession(timeout=timeout) as session:
            async with session.get("https://commons.wikimedia.org/w/api.php", params=params,
                                   headers={"User-Agent": "TelegramMusicBot/1.0"}) as resp:
                resp.raise_for_status()
                payload = await resp.json()
        results = []
        for page in (payload.get("query") or {}).get("pages", {}).values():
            info = (page.get("imageinfo") or [{}])[0]
            meta = info.get("extmetadata") or {}
            license_name = (meta.get("LicenseShortName") or {}).get("value", "").lower()
            if not any(term in license_name for term in ("cc0", "cc by", "cc-by", "public domain")):
                continue
            url = info.get("url")
            if not url or not url.lower().split("?")[0].endswith((".mp3", ".ogg", ".oga", ".flac", ".wav")):
                continue
            title = page.get("title", "Audio").removeprefix("File:")
            results.append({
                "url": url, "file_url": url, "source": "Wikimedia Commons",
                "title": title, "author": (meta.get("Artist") or {}).get("value", ""),
                "duration": None,
            })
        return results
    except Exception as exc:
        logging.info("Wikimedia audio search unavailable: %s", clean_error(exc))
        return []


async def search_ccmixter_tracks(query: str) -> list[dict]:
    """Ищет композиции ccMixter через публичный RSS API; берёт только CC BY/SA и Public Domain."""
    timeout = aiohttp.ClientTimeout(total=18)
    results = []
    headers = {"User-Agent": "TelegramMusicBot/1.0"}
    for license_code in ("by", "sa", "pd"):
        params = {
            "f": "rss", "search": query, "search_type": "all",
            "limit": 10, "lic": license_code,
        }
        try:
            async with aiohttp.ClientSession(timeout=timeout, headers=headers) as session:
                async with session.get("https://ccmixter.org/api/query", params=params) as resp:
                    resp.raise_for_status()
                    body = await resp.read()
            root = ET.fromstring(body)
            for entry in root.findall(".//item"):
                title = (entry.findtext("title") or query).strip()
                creator = ""
                for child in list(entry):
                    if child.tag.lower().endswith("creator"):
                        creator = (child.text or "").strip()
                enclosure = entry.find("enclosure")
                audio_url = enclosure.get("url") if enclosure is not None else None
                if not audio_url:
                    for child in list(entry):
                        if child.tag.lower().endswith("content") and child.get("url"):
                            audio_url = child.get("url")
                            break
                if not audio_url or not audio_url.startswith("https://"):
                    continue
                if not re.search(r"\.(?:mp3|ogg|oga|wav|flac)(?:$|\?)", audio_url, re.I):
                    continue
                results.append({
                    "url": audio_url, "file_url": audio_url, "source": "ccMixter",
                    "title": title, "author": creator, "duration": None,
                })
        except Exception as exc:
            logging.info("ccMixter search unavailable (%s): %s", license_code, clean_error(exc))
    unique, seen = [], set()
    for item in results:
        if item["url"] not in seen:
            seen.add(item["url"])
            unique.append(item)
    return unique[:10]


async def search_openverse_audio(query: str) -> list[dict]:
    """Ищет аудио в Openverse без ключа; оставляет CC0, CC BY и CC BY-SA."""
    timeout = aiohttp.ClientTimeout(total=18, connect=8)
    params = {
        "q": query, "page_size": 10, "page": 1,
        "license": "cc0,by,by-sa",
    }
    try:
        async with aiohttp.ClientSession(
            timeout=timeout,
            headers={"User-Agent": "OlloyMusicBot/1.0 (open audio catalog search)"},
        ) as session:
            async with session.get("https://api.openverse.org/v1/audio/", params=params) as resp:
                resp.raise_for_status()
                payload = await resp.json()
        results = []
        for item in payload.get("results") or []:
            audio_url = item.get("url")
            if not audio_url or not str(audio_url).startswith("https://"):
                continue
            license_code = str(item.get("license") or "").lower()
            if license_code not in {"cc0", "by", "by-sa"}:
                continue
            results.append({
                "url": audio_url, "file_url": audio_url, "source": "Openverse",
                "title": item.get("title") or query,
                "author": item.get("creator") or "",
                "duration": item.get("duration"),
                "license": license_code,
                "license_url": item.get("license_url") or "",
                "attribution": item.get("attribution") or "",
                "landing_url": item.get("foreign_landing_url") or "",
            })
        return results
    except Exception as exc:
        logging.info("Openverse audio search unavailable: %s", clean_error(exc))
        return []


async def search_music_candidates(query: str, page: int = 0) -> list[dict]:
    """Параллельно ищет в YouTube, SoundCloud, Audius и открытых аудиоархивах."""
    normalized = " ".join(query.casefold().split())
    now = time.monotonic()
    cached = MUSIC_SEARCH_CACHE.get(normalized)
    if cached and now - cached[0] < MUSIC_SEARCH_CACHE_TTL:
        found = cached[1]
    else:
        loop = asyncio.get_running_loop()

        def _search_source(prefix: str, source: str) -> list[dict]:
            results = []
            options = {
                "quiet": True, "no_warnings": True, "skip_download": True,
                "extract_flat": "in_playlist", "socket_timeout": 12,
            }
            try:
                # Отдельный экземпляр YoutubeDL на поток: экземпляр не разделяется
                # между параллельными запросами к разным каталогам.
                with YoutubeDL(_with_local_cookies(options)) as ydl:
                    data = ydl.extract_info(prefix + query, download=False)
                for item in (data or {}).get("entries") or []:
                    if not item:
                        continue
                    url = item.get("webpage_url") or item.get("url")
                    if url and not str(url).startswith(("http://", "https://")):
                        url = ("https://www.youtube.com/watch?v=" + str(url)
                               if source == "YouTube" else "https://soundcloud.com/" + str(url))
                    if not url:
                        continue
                    results.append({
                        "url": url, "source": source,
                        "title": item.get("title") or query,
                        "author": item.get("uploader") or item.get("channel") or "",
                        "duration": item.get("duration"),
                    })
            except Exception as exc:
                logging.info("%s search unavailable: %s", source, clean_error(exc))
            return results

        soundcloud, youtube, audius, archive_audio, wikimedia, ccmixter, openverse = await asyncio.gather(
            loop.run_in_executor(None, _search_source, "scsearch10:", "SoundCloud"),
            loop.run_in_executor(None, _search_source, "ytsearch10:", "YouTube"),
            search_audius_tracks(query),
            search_archive_audio(query),
            search_wikimedia_audio(query),
            search_ccmixter_tracks(query),
            search_openverse_audio(query),
        )
        found, seen = [], set()
        for item in audius + openverse + ccmixter + archive_audio + wikimedia + soundcloud + youtube:
            if item["url"] not in seen:
                seen.add(item["url"])
                found.append(item)
        MUSIC_SEARCH_CACHE[normalized] = (time.monotonic(), found)
        if len(MUSIC_SEARCH_CACHE) > MUSIC_SEARCH_CACHE_MAX:
            oldest = min(MUSIC_SEARCH_CACHE, key=lambda key: MUSIC_SEARCH_CACHE[key][0])
            MUSIC_SEARCH_CACHE.pop(oldest, None)

    start = max(0, page) * 10
    return [dict(item) for item in found[start:start + 10]]



def music_query_matches_results(query: str, items: list[dict]) -> bool:
    """Отсекает случайный текст, если найденные композиции не связаны с запросом."""
    query_tokens = re.findall(r"[^\\W_]{2,}", query.casefold(), flags=re.UNICODE)
    if not query_tokens:
        return False

    candidates = []
    for item in items:
        candidates.append(
            f"{item.get('title') or ''} {item.get('author') or ''}".casefold()
        )

    if len(query_tokens) > 1:
        matched = sum(
            1 for token in query_tokens
            if any(token in candidate for candidate in candidates)
        )
        return matched >= max(1, (len(query_tokens) + 1) // 2)

    token = query_tokens[0]
    if len(token) < 8:
        return True

    normalized_query = re.sub(r"[^\\w]", "", token, flags=re.UNICODE)
    best_score = 0.0
    for candidate in candidates:
        normalized_candidate = re.sub(r"[^\\w]", "", candidate, flags=re.UNICODE)
        if normalized_query and normalized_query in normalized_candidate:
            return True
        best_score = max(
            best_score,
            difflib.SequenceMatcher(None, normalized_query, normalized_candidate).ratio(),
        )
        for word in re.findall(r"[^\\W_]{3,}", candidate, flags=re.UNICODE):
            best_score = max(
                best_score,
                difflib.SequenceMatcher(None, normalized_query, word).ratio(),
            )
    return best_score >= 0.72


def music_search_links(query: str) -> str:
    """Возвращает прямые страницы поиска в популярных музыкальных каталогах."""
    from urllib.parse import quote_plus
    q = quote_plus(query)
    return (
        "Не удалось безопасно получить аудиофайл автоматически. Вот поиск в каталогах:\n"
        f'YouTube: https://www.youtube.com/results?search_query={q}\n'
        f'SoundCloud: https://soundcloud.com/search/sounds?q={q}\n'
        f'Spotify: https://open.spotify.com/search/{q}\n'
        f'Яндекс Музыка: https://music.yandex.ru/search?text={q}'
    )


PENDING_MUSIC_SEARCHES = {}


def music_duration_label(seconds):
    if not seconds:
        return "--:--"
    seconds = int(seconds)
    return f"{seconds // 60}:{seconds % 60:02d}"


def music_results_keyboard(chat_id: int, page: int, count: int):
    rows = []
    for start in range(0, min(count, 10), 5):
        rows.append([
            InlineKeyboardButton(
                text=str(i + 1),
                callback_data=f"music:pick:{chat_id}:{page}:{i}",
            )
            for i in range(start, min(start + 5, count, 10))
        ])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(text="⬅️", callback_data=f"music:page:{chat_id}:{page-1}"))
    nav.append(InlineKeyboardButton(text="❌", callback_data=f"music:cancel:{chat_id}"))
    nav.append(InlineKeyboardButton(text="➡️", callback_data=f"music:page:{chat_id}:{page+1}"))
    rows.append(nav)
    return InlineKeyboardMarkup(inline_keyboard=rows)


def music_results_text(query: str, items: list[dict], page: int):
    lines = [f"🔎 {html.escape(query)}\n"]
    for i, item in enumerate(items, 1):
        title = html.escape(item.get("title") or query)
        author = html.escape(item.get("author") or item.get("source") or "")
        duration = music_duration_label(item.get("duration"))
        lines.append(f"{i}. {title}" + (f" — {author}" if author else "") + f"  {duration}")
    lines.append(f"\nСтраница {page + 1}. Выберите номер композиции:")
    return "\n".join(lines)


@dp.message(lambda m: m.text and not m.text.startswith("/") and not ANY_LINK_RE.search(m.text) and len(m.text.strip()) >= 2)
async def on_music_search_text(m: Message):
    """Показывает список найденных композиций с выбором номера, как в музыкальном боте."""
    if m.chat.type != "private":
        return
    register_user(m.from_user)
    if not setting("mp3"):
        return await m.answer("Поиск музыки временно отключён администратором.")
    access_error = user_access_error(m.from_user.id, "mp3")
    if access_error:
        return await m.answer(access_error)
    query = m.text.strip()
    if len(query) > 120:
        return await m.answer("Слишком длинный запрос. Напишите название песни или исполнителя короче.")

    status = await m.answer("🔎 Ищу композиции…")
    try:
        items = await search_music_candidates(query, 0)
        if not items or not music_query_matches_results(query, items):
            await status.edit_text("Музыки нет.")
            return
        record_feature_usage("music_search", m.from_user.id)
        PENDING_MUSIC_SEARCHES[m.chat.id] = {
            "user_id": m.from_user.id, "query": query, "page": 0, "items": items,
        }
        await status.edit_text(
            music_results_text(query, items, 0),
            parse_mode="HTML",
            reply_markup=music_results_keyboard(m.chat.id, 0, len(items)),
            disable_web_page_preview=True,
        )
    except Exception as exc:
        record_error("music_search", exc)
        await status.edit_text("Музыки нет.")


@dp.callback_query(F.data.startswith("music:"))
async def music_search_callback(c: CallbackQuery):
    parts = c.data.split(":")
    action = parts[1]
    try:
        chat_id = int(parts[2])
    except (IndexError, ValueError):
        return await c.answer("Запрос устарел.", show_alert=True)
    if c.from_user.id != chat_id:
        return await c.answer("Это меню поиска другого пользователя.", show_alert=True)
    state = PENDING_MUSIC_SEARCHES.get(chat_id)
    if not state or state["user_id"] != c.from_user.id:
        return await c.answer("Результаты устарели. Отправьте запрос ещё раз.", show_alert=True)

    if action == "cancel":
        PENDING_MUSIC_SEARCHES.pop(chat_id, None)
        await c.message.edit_text("Поиск музыки отменён.")
        return await c.answer()

    if action == "page":
        try:
            page = max(0, int(parts[3]))
        except (IndexError, ValueError):
            return await c.answer("Некорректная страница.", show_alert=True)
        await c.answer("Загружаю…")
        try:
            items = await search_music_candidates(state["query"], page)
            if not items:
                return await c.answer("Музыки нет.", show_alert=True)
            state.update({"page": page, "items": items})
            await c.message.edit_text(
                music_results_text(state["query"], items, page),
                parse_mode="HTML",
                reply_markup=music_results_keyboard(chat_id, page, len(items)),
                disable_web_page_preview=True,
            )
        except Exception as exc:
            record_error("music_search_page", exc)
            await c.answer("Не удалось загрузить страницу.", show_alert=True)
        return

    if action == "pick":
        try:
            page, index = int(parts[3]), int(parts[4])
        except (IndexError, ValueError):
            return await c.answer("Некорректный выбор.", show_alert=True)
        if page != state["page"] or index < 0 or index >= len(state["items"]):
            return await c.answer("Результат устарел. Выполните поиск заново.", show_alert=True)
        selected_item = state["items"][index]
        await c.answer("Скачиваю выбранную композицию…")
        await c.message.edit_text(
            f"⏳ Загружаю: {html.escape(selected_item.get('title') or state['query'])}",
            parse_mode="HTML",
        )
        path = None
        item = selected_item
        last_error = None
        try:
            # Сначала выбранный результат, затем альтернативы из YouTube/SoundCloud.
            # Поиск использует существующий кэш; сетевые запросы не дублируются без необходимости.
            candidates = [selected_item]
            for candidate_page in (0, 1):
                try:
                    alternatives = await search_music_candidates(state["query"], candidate_page)
                except Exception as search_error:
                    logging.info("Music fallback search failed: %s", clean_error(search_error))
                    continue
                for candidate in alternatives:
                    if candidate.get("url") and all(
                        candidate["url"] != existing.get("url") for existing in candidates
                    ):
                        candidates.append(candidate)

            # Приоритет — другой источник: если SoundCloud отказал, первым пробуем YouTube, и наоборот.
            candidates[1:] = sorted(
                candidates[1:],
                key=lambda candidate: (
                    candidate.get("source") == selected_item.get("source"),
                    candidate.get("source") or "",
                ),
            )
            candidates = candidates[:6]

            for attempt, candidate in enumerate(candidates, start=1):
                item = candidate
                try:
                    if candidate.get("source") == "Audius" and candidate.get("track_id"):
                        path, meta = await download_audius_track(candidate["track_id"])
                    elif candidate.get("file_url"):
                        tmp_dir = tempfile.mkdtemp(prefix="open_audio_")
                        path = os.path.join(tmp_dir, "audio" + os.path.splitext(candidate["file_url"].split("?")[0])[1])
                        timeout = aiohttp.ClientTimeout(total=180)
                        async with aiohttp.ClientSession(timeout=timeout) as session:
                            async with session.get(candidate["file_url"]) as response:
                                response.raise_for_status()
                                content_length = response.headers.get("Content-Length")
                                if content_length and int(content_length) > 49 * 1024 * 1024:
                                    raise ValueError("Аудиофайл превышает лимит Telegram (49 МБ)")
                                downloaded = 0
                                with open(path, "wb") as output:
                                    async for chunk in response.content.iter_chunked(256 * 1024):
                                        downloaded += len(chunk)
                                        if downloaded > 49 * 1024 * 1024:
                                            raise ValueError("Аудиофайл превышает лимит Telegram (49 МБ)")
                                        output.write(chunk)
                        if os.path.getsize(path) < 1024:
                            raise ValueError("Источник вернул пустой аудиофайл")
                        meta = {
                            "title": candidate.get("title", ""),
                            "author": candidate.get("author", ""),
                            "source": candidate.get("source", ""),
                            "license": candidate.get("license_url") or candidate.get("license", ""),
                            "attribution": candidate.get("attribution", ""),
                            "landing_url": candidate.get("landing_url", ""),
                        }
                    else:
                        try:
                            path, meta = await download_audio(candidate["url"])
                        except Exception as convert_error:
                            if "ffmpeg" not in str(convert_error).lower():
                                raise
                            path, meta = await download_audio_native(candidate["url"])
                    break
                except Exception as candidate_error:
                    last_error = candidate_error
                    logging.warning(
                        "Music source %s failed (%s): %s",
                        candidate.get("source", "unknown"),
                        candidate.get("url", ""),
                        clean_error(candidate_error),
                    )
                    if path:
                        shutil.rmtree(os.path.dirname(path), ignore_errors=True)
                        path = None

            if not path:
                raise last_error or RuntimeError("Все доступные музыкальные источники недоступны")

            title = meta.get("title") or item.get("title") or state["query"]
            author = meta.get("author") or item.get("author") or ""
            await c.message.answer_audio(
                FSInputFile(path), title=title[:64] or None,
                performer=author[:64] or None,
                caption="\n".join(part for part in [
                f"🎵 {html.escape(title)}",
                f"👤 {html.escape(author)}" if author else "",
                f"Источник: {html.escape(str(meta.get('source') or item.get('source') or ''))}" if (meta.get("source") or item.get("source")) else "",
                f"Лицензия: {html.escape(str(meta.get('license') or item.get('license_url') or item.get('license') or ''))}" if (meta.get("license") or item.get("license_url") or item.get("license")) else "",
                html.escape(str(meta.get("attribution") or item.get("attribution") or "")) if (meta.get("attribution") or item.get("attribution")) else "",
            ] if part)[:1024],
            )
            record_service("Music search", True)
            record_feature_usage("music_search_download", c.from_user.id)
            if OWNER_ID is None or c.from_user.id != OWNER_ID:
                record_user_download(c.from_user.id, service="Music search")
            PENDING_MUSIC_SEARCHES.pop(chat_id, None)
            await c.message.delete()
        except Exception as exc:
            record_service("Music search", False)
            record_error("music_search_download", exc)
            await c.message.edit_text("Музыки нет.")
        finally:
            if path:
                shutil.rmtree(os.path.dirname(path), ignore_errors=True)


@dp.business_connection()
async def on_connection(bc: BusinessConnection):
    db.execute(
        "INSERT OR REPLACE INTO owners VALUES (?,?,?)",
        (bc.id, bc.user.id, bc.user_chat_id),
    )
    db.commit()
    if bc.is_enabled:
        lang = get_lang(bc.user_chat_id)
        await bot.send_message(bc.user_chat_id, t("connected", lang))


@dp.business_message()
async def on_message(m: Message):
    owner_id, owner_chat = owner_of(m.business_connection_id)
    if owner_id is None:
        return

    if m.from_user.id == owner_id:
        return  # сообщения владельца не обрабатываем

    # Собеседник Telegram Business — отдельный контакт, не пользователь бота.
    register_business_contact(m.from_user)

    mtype, file_id = extract_media(m)
    text = m.text or m.caption or ""
    db.execute(
        """INSERT OR REPLACE INTO msgs
           (conn_id, chat_id, msg_id, sender, text, mtype, file_id, sender_id, sender_username, created_at)
           VALUES (?,?,?,?,?,?,?,?,?,?)""",
        (m.business_connection_id, m.chat.id, m.message_id,
         m.from_user.full_name, text, mtype, file_id, m.from_user.id,
          m.from_user.username or "", int(time.time())),
    )
    db.commit()
    log_event(m.business_connection_id, m.chat.id, m.from_user.full_name, "message")
    # Медиа больше не пересылается сразу — только сохраняется,
    # чтобы прислать копию, если сообщение потом отредактируют или удалят.

    # Если собеседник прислал ссылку (Instagram/TikTok/YouTube) — скачиваем
    # и присылаем медиа владельцу в чат с ботом.
    match = SOCIAL_RE.search(text) if text and setting("media") else None
    if match:
        access_error = user_access_error(m.from_user.id, "media")
        if access_error:
            await bot.send_message(owner_chat, f"Пользователь {m.from_user.id}: {access_error}")
            return
        lang = get_lang(owner_chat)
        service = next((name for name, pattern in [
            ("Instagram", INSTAGRAM_RE), ("TikTok", TIKTOK_RE), ("YouTube", YOUTUBE_RE),
            ("Pinterest", PINTEREST_RE), ("Threads", THREADS_RE), ("X/Twitter", TWITTER_RE), ("VK", VK_RE)
        ] if pattern.search(match.group(0))), "Other")
        platform_setting = {
            "YouTube": "platform_youtube", "Instagram": "platform_instagram",
            "TikTok": "platform_tiktok", "Pinterest": "platform_pinterest",
            "Threads": "platform_threads", "X/Twitter": "platform_twitter",
            "VK": "platform_vk",
        }.get(service)
        if platform_setting and not setting(platform_setting):
            return
        try:
            files, meta = await download_media(match.group(0))
            prefix = t("media_from_contact", lang).format(name=m.from_user.full_name)
            caption = build_meta_caption(meta, lang, prefix=prefix)
            for i, path in enumerate(files):
                try:
                    await send_downloaded_file((bot, owner_chat), path, caption if i == 0 else None, instagram=service == "Instagram")
                finally:
                    shutil.rmtree(os.path.dirname(path), ignore_errors=True)
            record_service(service, True)
            if service == "YouTube":
                record_feature_usage("youtube_video", m.from_user.id)
            elif service == "Instagram":
                record_feature_usage("instagram_video", m.from_user.id)
            if OWNER_ID is None or m.from_user.id != OWNER_ID:
                record_user_download(m.from_user.id, service=service)
            if service != "YouTube":
                key = secrets.token_urlsafe(5).replace("-", "").replace("_", "")[:8]
                PENDING_DOWNLOADS[key] = {
                    "url": match.group(0), "user_id": m.from_user.id,
                    "allowed_user_id": owner_id, "service": service,
                    "stats_user_id": m.from_user.id,
                }
                await bot.send_message(owner_chat, "Нужно ещё аудио в MP3?", reply_markup=InlineKeyboardMarkup(inline_keyboard=[
                    [InlineKeyboardButton(text="🎵 Да, отправить аудио", callback_data=f"dlq:{key}:a:0"),
                     InlineKeyboardButton(text="Нет, спасибо", callback_data=f"dlskip:{key}")]
                ]))
        except Exception as e:
            record_service(service, False)
            record_error("business_download:" + service, e)
            await bot.send_message(owner_chat, t("insta_failed", lang).format(error=clean_error(e)))
            return


@dp.edited_business_message()
async def on_edit(m: Message):
    if not setting("monitor"):
        return
    owner_id, owner_chat = owner_of(m.business_connection_id)
    if owner_id is None or m.from_user.id == owner_id:
        return
    lang = get_lang(owner_chat)
    row = db.execute(
        "SELECT text FROM msgs WHERE conn_id=? AND chat_id=? AND msg_id=?",
        (m.business_connection_id, m.chat.id, m.message_id),
    ).fetchone()
    old_raw = row[0] if row else t("no_saved_text", lang)
    new_raw = m.text or m.caption or ""
    old = html.escape(old_raw)
    new = html.escape(new_raw)
    await bot.send_message(
        owner_chat,
        t("edited", lang).format(who=who(m.from_user), old=old, new=new),
        parse_mode="HTML",
    )
    log_event(m.business_connection_id, m.chat.id, m.from_user.full_name, "edited")
    db.execute(
        "UPDATE msgs SET text=? WHERE conn_id=? AND chat_id=? AND msg_id=?",
        (new_raw, m.business_connection_id, m.chat.id, m.message_id),
    )
    db.commit()


@dp.deleted_business_messages()
async def on_delete(d: BusinessMessagesDeleted):
    if not setting("monitor"):
        return
    owner_id, owner_chat = owner_of(d.business_connection_id)
    if owner_id is None:
        return
    for msg_id in d.message_ids:
        row = db.execute(
            "SELECT sender, sender_username, sender_id, text, mtype, file_id FROM msgs "
            "WHERE conn_id=? AND chat_id=? AND msg_id=?",
            (d.business_connection_id, d.chat.id, msg_id),
        ).fetchone()
        if not row:
            continue
        sender, sender_username, sender_id, text, mtype, file_id = row
        lang = get_lang(owner_chat)
        sender_label = who_fields(sender, sender_username, sender_id)
        caption = (t("deleted", lang).format(name=sender_label) + f"\n\n{text}").strip()
        if mtype and file_id:
            await send_media(owner_chat, mtype, file_id, caption)
        else:
            await bot.send_message(owner_chat, caption)
        log_event(d.business_connection_id, d.chat.id, sender, "deleted")



KUDAGO_API_URL = "https://kudago.com/public-api/v1.4/events/"
CONCERTS_POLL_INTERVAL = 6 * 60 * 60


def _concert_event_text(event: dict) -> str:
    title = html.escape(str(event.get("title") or "Концерт"))
    dates = event.get("dates") or []
    date_text = "Дата уточняется"
    if isinstance(dates, list) and dates:
        first = dates[0]
        if isinstance(first, dict):
            stamp = first.get("start") or first.get("start_date")
            if stamp:
                try:
                    if isinstance(stamp, (int, float)):
                        date_text = time.strftime("%d.%m.%Y %H:%M", time.localtime(float(stamp)))
                    else:
                        date_text = html.escape(str(stamp).replace("T", " ")[:16])
                except (ValueError, TypeError, OSError):
                    pass
    place = event.get("place")
    if isinstance(place, dict):
        place_name = place.get("title") or place.get("name") or ""
        address = place.get("address") or ""
    else:
        place_name, address = str(place or ""), ""
    venue = html.escape(str(place_name or "Площадка уточняется"))
    if address:
        venue += " — " + html.escape(str(address))
    price = event.get("price")
    price_text = "Бесплатно" if event.get("is_free") else (html.escape(str(price)[:180]) if price else "Цена уточняется")
    url = str(event.get("site_url") or "")
    if not url.startswith("https://"):
        url = "https://kudago.com/msk/"
    safe_url = html.escape(url, quote=True)
    return (
        "🎤 <b>Новый концерт в Москве</b>\n\n"
        f"<b>{title}</b>\n"
        f"📅 {date_text}\n"
        f"📍 {venue}\n"
        f"🎟 {price_text}\n\n"
        f'<a href="{safe_url}">Подробнее и билеты</a>'
    )


async def _fetch_moscow_concerts() -> list[dict] | None:
    params = {
        "lang": "ru", "location": "msk", "actual_since": int(time.time()),
        "categories": "concert", "page_size": 100,
        "fields": "id,title,dates,place,price,is_free,site_url,categories",
        "expand": "dates,place", "text_format": "plain",
        "order_by": "-publication_date",
    }
    timeout = aiohttp.ClientTimeout(total=25, connect=10)
    try:
        async with aiohttp.ClientSession(
            timeout=timeout,
            headers={
                "User-Agent": "Mozilla/5.0 (compatible; YashirinBot/1.0; +https://t.me/Yash1rin_bot)",
                "Accept": "application/json,text/plain,*/*",
                "Referer": "https://kudago.com/",
            },
        ) as session:
            async with session.get(KUDAGO_API_URL, params=params) as response:
                response.raise_for_status()
                payload = await response.json(content_type=None)
        events = payload.get("results")
        if not isinstance(events, list):
            raise ValueError("KudaGo вернул неожиданный формат списка событий")
        return [event for event in events if isinstance(event, dict) and event.get("id")]
    except Exception as exc:
        logging.warning("Moscow concerts fetch failed: %s", clean_error(exc))
        record_error("concerts_api", exc)
        return None


async def _broadcast_new_concert(event: dict) -> tuple[int, int]:
    user_ids = [
        row[0] for row in db.execute(
            "SELECT user_id FROM user_profiles WHERE started=1 ORDER BY user_id"
        ).fetchall()
    ]
    message = _concert_event_text(event)
    sent = failed = 0
    for user_id in user_ids:
        try:
            await bot.send_message(user_id, message, parse_mode="HTML", disable_web_page_preview=True)
            sent += 1
        except Exception as exc:
            failed += 1
            logging.info("Concert notification failed for user %s: %s", user_id, clean_error(exc))
        await asyncio.sleep(0.05)
    return sent, failed


async def concerts_monitor():
    """Первый успешный опрос создаёт базовую отметку; далее рассылаются только новые ID."""
    await asyncio.sleep(20)
    while True:
        try:
            events = await _fetch_moscow_concerts()
            if events is not None:
                initialized = db.execute(
                    "SELECT value FROM bot_runtime_state WHERE key='concerts_baseline_done'"
                ).fetchone()
                if not initialized:
                    for event in events:
                        db.execute(
                            "INSERT OR IGNORE INTO concerts_seen(event_id,title,first_seen_at) VALUES (?,?,?)",
                            (int(event["id"]), str(event.get("title") or "")[:500], int(time.time())),
                        )
                    if events:
                        db.execute(
                            "INSERT OR REPLACE INTO bot_runtime_state(key,value) VALUES ('concerts_baseline_done','1')"
                        )
                        db.commit()
                        logging.info("Moscow concerts baseline saved: %s events", len(events))
                else:
                    for event in events:
                        event_id = int(event["id"])
                        cur = db.execute(
                            "INSERT OR IGNORE INTO concerts_seen(event_id,title,first_seen_at) VALUES (?,?,?)",
                            (event_id, str(event.get("title") or "")[:500], int(time.time())),
                        )
                        db.commit()
                        if cur.rowcount:
                            sent, failed = await _broadcast_new_concert(event)
                            logging.info("New Moscow concert %s: delivered=%s failed=%s", event_id, sent, failed)
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            logging.exception("Moscow concerts monitor failed: %s", clean_error(exc))
            record_error("concerts_monitor", exc)
        await asyncio.sleep(CONCERTS_POLL_INTERVAL)


# ---------------------------------------------------------------------------
# Private HTTP API for the Telegram Mini App admin console.
# The public-facing API is protected by a service-to-service bearer secret.
# Melo validates Telegram initData and admin membership before proxying here.
# ---------------------------------------------------------------------------

ADMIN_API_SECRET = os.getenv("ADMIN_API_SECRET", "")
ADMIN_API_PORT = int(os.getenv("PORT", "8080"))


@web.middleware
async def admin_api_auth(request, handler):
    if request.path in ("/health", "/admin-api/health"):
        return await handler(request)
    supplied = request.headers.get("X-Admin-Service-Token", "")
    if not ADMIN_API_SECRET or not secrets.compare_digest(supplied, ADMIN_API_SECRET):
        return web.json_response({"detail": "Unauthorized"}, status=401)
    init_data = request.headers.get("X-Telegram-Init-Data", "")
    try:
        parsed = dict(urllib.parse.parse_qsl(init_data, keep_blank_values=True))
        auth_date = int(parsed.get("auth_date", "0"))
        if not init_data or time.time() - auth_date > 86400 or auth_date > time.time() + 60:
            raise ValueError("Expired Telegram initData")
        secret_key = hmac.new(b"WebAppData", TOKEN.encode(), hashlib.sha256).digest()
        check_string = "\n".join(f"{k}={v}" for k, v in sorted(parsed.items()) if k != "hash")
        expected = hmac.new(secret_key, check_string.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(expected, parsed.get("hash", "")):
            raise ValueError("Invalid Telegram initData")
        telegram_user = json.loads(parsed.get("user", "{}"))
        admin_id = int(telegram_user.get("id", 0))
        if not admin_id or not is_admin(admin_id):
            raise PermissionError("Admin access required")
        request["admin_user_id"] = admin_id
    except PermissionError:
        return web.json_response({"detail": "Admin access required"}, status=403)
    except Exception as exc:
        # Never log initData, its hash, user payload, or bot token.
        logging.warning(
            "Admin Mini App authentication rejected: %s: %s",
            type(exc).__name__,
            str(exc)[:160],
        )
        return web.json_response({"detail": "Invalid Telegram initData"}, status=401)
    return await handler(request)


async def admin_api_health(request):
    return web.json_response({"status": "ok", "service": "yashirin-bot-admin-api"})


async def admin_api_overview(request):
    now = int(time.time())
    users = db.execute("SELECT COUNT(*) FROM user_profiles WHERE started=1").fetchone()[0]
    active = db.execute(
        "SELECT COUNT(*) FROM user_profiles WHERE started=1 AND last_active_at>=?",
        (now - 86400,),
    ).fetchone()[0]
    # user_usage is the durable aggregate updated by every successful download handler.
    # download_history is retained for detailed recent records and may be incomplete for legacy data.
    downloads = db.execute("SELECT COALESCE(SUM(downloads),0) FROM user_usage").fetchone()[0]
    today = time.strftime("%Y-%m-%d", time.gmtime())
    downloads_today = db.execute(
        "SELECT COALESCE(SUM(downloads),0) FROM user_usage WHERE day=?",
        (today,),
    ).fetchone()[0]
    services = [
        {"service": row[0], "requests": row[1], "successes": row[2], "failures": row[3]}
        for row in db.execute(
            "SELECT service,requests,successes,failures FROM service_stats ORDER BY requests DESC"
        ).fetchall()
    ]
    return web.json_response({
        "users_total": users, "active_24h": active,
        "downloads_total": downloads, "downloads_today": downloads_today,
        "active_downloads": ACTIVE_DOWNLOADS,
        "uptime_seconds": int(time.monotonic() - STARTED_AT),
        "services": services,
    })


async def admin_api_users(request):
    q = (request.query.get("q") or "").strip()[:100]
    try:
        limit = max(1, min(100, int(request.query.get("limit", "50"))))
        offset = max(0, int(request.query.get("offset", "0")))
    except ValueError:
        return web.json_response({"detail": "Invalid pagination"}, status=400)
    where = "WHERE p.started=1"
    params = []
    if q:
        if q.isdigit():
            where += " AND (p.user_id=? OR p.username LIKE ? OR p.first_name LIKE ?)"
            params.extend([int(q), f"%{q}%", f"%{q}%"])
        else:
            where += " AND (p.username LIKE ? OR p.first_name LIKE ?)"
            params.extend([f"%{q.lstrip('@')}%", f"%{q}%"])
    total = db.execute(f"SELECT COUNT(*) FROM user_profiles p {where}", params).fetchone()[0]
    rows = db.execute(
        f"""SELECT p.user_id,p.first_name,p.username,p.registered_at,p.last_active_at,
                   COALESCE(l.plan,'Unlimited'),COALESCE(l.daily_limit,-1),
                   COALESCE(l.blocked,0),l.subscription_until,
                   COALESCE((SELECT SUM(downloads) FROM user_usage u WHERE u.user_id=p.user_id),0),
                   COALESCE((SELECT SUM(u.downloads) FROM user_usage u WHERE u.user_id=p.user_id),0)
            FROM user_profiles p LEFT JOIN user_limits l ON l.user_id=p.user_id
            {where} ORDER BY p.last_active_at DESC LIMIT ? OFFSET ?""",
        [*params, limit, offset],
    ).fetchall()
    return web.json_response({
        "total": total, "limit": limit, "offset": offset,
        "users": [{
            "user_id": r[0], "first_name": r[1], "username": r[2],
            "registered_at": r[3], "last_active_at": r[4], "plan": r[5],
            "daily_limit": r[6], "blocked": bool(r[7]), "subscription_until": r[8],
            "downloads_today": r[9], "downloads_total": r[10],
        } for r in rows],
    })


async def admin_api_update_user(request):
    try:
        uid = int(request.match_info["user_id"])
        body = await request.json()
    except (ValueError, TypeError):
        return web.json_response({"detail": "Invalid request"}, status=400)
    exists = db.execute("SELECT 1 FROM user_profiles WHERE user_id=? AND started=1", (uid,)).fetchone()
    if not exists:
        return web.json_response({"detail": "Started bot user not found"}, status=404)
    allowed = {"plan", "daily_limit", "blocked", "subscription_days"}
    if not isinstance(body, dict) or not body or set(body) - allowed:
        return web.json_response({"detail": "Unsupported fields"}, status=400)
    row = db.execute(
        "SELECT plan,daily_limit,blocked,allow_mp3,subscription_until FROM user_limits WHERE user_id=?",
        (uid,),
    ).fetchone()
    current = list(row or ("Unlimited", -1, 0, 1, None))
    if "plan" in body:
        plans = {"Free": 5, "Premium": 50, "VIP": 200, "Unlimited": -1}
        plan = str(body["plan"])
        if plan not in plans:
            return web.json_response({"detail": "Invalid plan"}, status=400)
        current[0], current[1] = plan, plans[plan]
    if "daily_limit" in body:
        try:
            value = int(body["daily_limit"])
            if value < -1: raise ValueError
            current[1] = value
            if "plan" not in body: current[0] = "Custom"
        except (ValueError, TypeError):
            return web.json_response({"detail": "Invalid daily_limit"}, status=400)
    if "blocked" in body:
        if not isinstance(body["blocked"], bool):
            return web.json_response({"detail": "blocked must be boolean"}, status=400)
        current[2] = int(body["blocked"])
    if "subscription_days" in body:
        try:
            days = int(body["subscription_days"])
            if days < 0 or days > 3650: raise ValueError
            current[4] = int(time.time()) + days * 86400 if days else None
        except (ValueError, TypeError):
            return web.json_response({"detail": "Invalid subscription_days"}, status=400)
    db.execute(
        """INSERT INTO user_limits(user_id,plan,daily_limit,blocked,allow_mp3,subscription_until)
           VALUES(?,?,?,?,?,?) ON CONFLICT(user_id) DO UPDATE SET
           plan=excluded.plan,daily_limit=excluded.daily_limit,blocked=excluded.blocked,
           allow_mp3=excluded.allow_mp3,subscription_until=excluded.subscription_until""",
        (uid, *current),
    )
    db.commit()
    audit("admin_api_update_user", uid, ",".join(sorted(body.keys())))
    return web.json_response({"ok": True, "user_id": uid})


async def admin_api_broadcast(request):
    try:
        body = await request.json()
        message = str(body.get("text", "")).strip()
    except Exception:
        return web.json_response({"detail": "Invalid JSON"}, status=400)
    if not message or len(message) > 4000:
        return web.json_response({"detail": "Text must contain 1–4000 characters"}, status=400)
    ids = [r[0] for r in db.execute(
        "SELECT user_id FROM user_profiles WHERE started=1 ORDER BY user_id"
    ).fetchall()]
    sent = failed = 0
    for uid in ids:
        try:
            await bot.send_message(uid, message)
            sent += 1
        except Exception as exc:
            failed += 1
            record_error("admin_api_broadcast", exc)
        await asyncio.sleep(0.05)
    audit("admin_api_broadcast", None, f"sent={sent}; failed={failed}")
    return web.json_response({"ok": True, "total": len(ids), "sent": sent, "failed": failed})


async def start_admin_http_api():
    if not ADMIN_API_SECRET:
        logging.warning("ADMIN_API_SECRET is missing; private admin HTTP API disabled")
        return None
    app = web.Application(middlewares=[admin_api_auth], client_max_size=64 * 1024)
    app.router.add_get("/health", admin_api_health)
    app.router.add_get("/admin-api/health", admin_api_health)
    app.router.add_get("/admin-api/overview", admin_api_overview)
    app.router.add_get("/admin-api/users", admin_api_users)
    app.router.add_patch("/admin-api/users/{user_id}", admin_api_update_user)
    app.router.add_post("/admin-api/broadcast", admin_api_broadcast)
    runner = web.AppRunner(app, access_log=None)
    await runner.setup()
    site = web.TCPSite(runner, "0.0.0.0", ADMIN_API_PORT)
    await site.start()
    logging.info("Private admin API listening on port %s", ADMIN_API_PORT)
    return runner


async def main():
    # Keep the existing admin menu unchanged; game preview is owner-only via /games.
    panel_url = os.getenv("ADMIN_PANEL_URL", "").strip()
    if panel_url:
        try:
            await bot.set_chat_menu_button(
                menu_button=MenuButtonWebApp(
                    text="Админ-панель",
                    web_app=WebAppInfo(url=panel_url),
                )
            )
            logging.info("Telegram bot menu button updated to Yashirin admin panel")
        except Exception as exc:
            logging.warning("Could not update Telegram menu button: %s", clean_error(exc))

    # Give the configured owner a private menu button for the isolated game preview.
    # This runs before polling and does not change the menu for other users.
    if OWNER_ID and GAMES_TEST_URL:
        try:
            await bot.set_chat_menu_button(
                chat_id=OWNER_ID,
                menu_button=MenuButtonWebApp(
                    text="Yashirin Games",
                    web_app=WebAppInfo(url=GAMES_TEST_URL),
                ),
            )
            logging.info("Owner-only Yashirin Games test menu button updated")
        except Exception as exc:
            logging.warning("Could not update owner game menu button: %s", clean_error(exc))

    logging.basicConfig(level=logging.INFO)
    api_runner = await start_admin_http_api()
    monitor_task = asyncio.create_task(server_monitor())
    concerts_task = asyncio.create_task(concerts_monitor())
    try:
        await dp.start_polling(bot, allowed_updates=dp.resolve_used_update_types())
    finally:
        monitor_task.cancel()
        concerts_task.cancel()
        await asyncio.gather(monitor_task, concerts_task, return_exceptions=True)
        if api_runner:
            await api_runner.cleanup()


if __name__ == "__main__":
    asyncio.run(main())