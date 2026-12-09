#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
よみがえり窓 (Yomigaeri-mado) v0.11.0
Ubuntu の再インストール後に、前のアプリをまとめて入れ直すためのソフト。

  1. 今のパソコンに入っているアプリ（Snap / apt / Flatpak）をリストに書き出す
  2. 再インストール後にリストを開き、チェックを入れて選ぶ
  3. 「まとめてインストール」でパスワード1回だけで一括インストール
  4. GitHub で配布されている DEB アプリは、最新版を自動で取ってきて入れる
  5. 定番カタログ・目的別セットから、入っていない定番ソフトを選んで入れる
  6. リストの自動書き出し（毎日 / 毎週）と「これ1つで復元」スクリプト
  7. インストール後の設定（Mozc を入力ソースに追加 など）
  8. デスクトップの設定（壁紙・ドック・ショートカットなど）と
     個人データ（Mozc 辞書・フォントなど）のバックアップと復元
  9. PPA・外部の入手先（Chrome など）の登録も書き出して戻す
 10. かんたん復元：アプリ → 設定とデータ → 仕上げ を画面の案内どおりに進める
 11. 書き出しの世代管理（過去の何回分かを残す）と、書き出せていないときの通知
 12. お試しモード（何も変えずに、戻すと何が起きるかを確認）
 13. 新しい Ubuntu への引っ越し対応（入手先の版の名前を直し、使えないものを知らせる）
 14. Snap / Flatpak のアプリごとのデータの保存と、前回の書き出しとの違いの表示
 15. 窓シリーズ（作者の自作ソフト）を、カタログから最新版でまとめて入れる
 16. ブラウザのブックマーク（Firefox・Chrome など）の保存と復元
 17. 窓シリーズの新しいソフトを GitHub から自動で見つけてカタログに並べる
 18. 別のディストリ（Linux Mint・Kubuntu など）への引っ越し：Snap が使えなければ
     Flatpak 版に置きかえ、KDE・Cinnamon の設定や fcitx5 の設定も保存する
 19. もじ窓との連携：復元の仕上げで日本語入力の設定をもじ窓に任せる
 20. 大事なファイル（Android の鍵 .jks など）を外付け HDD・USB に確実にコピーし、
     再インストール後に元の場所へ戻す
 21. ホーム画面：「保存する」「元に戻す」「ソフトを探す」の3つと、今の状態の表示
 22. 大事なファイルをパスワードで暗号化して保存（GnuPG の AES256）
 23. 保存先を2か所以上にできる（USB と外付け HDD など）
 24. 保存の健康診断：保存したものが壊れていないか、戻せるかを確かめる
 25. もう1台を同じ環境に：個人データを除いた「セット」を作って、別のパソコンをそろえる

コマンドで使う場合:
  yomigaeri-mado --export フォルダ   リストと復元スクリプトを書き出す（画面なし）
  yomigaeri-mado --open リスト.json  リストを開いた状態で起動
  yomigaeri-mado --restore リスト.json  かんたん復元を始める

License: MIT  (c) 2026 飯田顕治
"""

import argparse
import ast
import base64
import datetime
import gzip
import hashlib
import json
import os
import platform
import re
import shlex
import sqlite3
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from html import escape as html_escape

APP_NAME = "よみがえり窓"
APP_VERSION = "0.11.1"
LIST_FORMAT = 1
HOME_REPO = "kenjiiida-commits/YomigaeriMado"

HERE = os.path.dirname(os.path.abspath(__file__))
CATALOG_PATH = os.path.join(HERE, "catalog.json")
CONFIG_DIR = os.path.join(
    os.environ.get("XDG_CONFIG_HOME", os.path.expanduser("~/.config")),
    "yomigaeri-mado")
CONFIG_PATH = os.path.join(CONFIG_DIR, "config.json")
SYSTEMD_DIR = os.path.expanduser("~/.config/systemd/user")
UNIT = "yomigaeri-mado-export"
RESTORE_SCRIPT = "よみがえり.sh"
ARCHIVE_DIR = "過去の書き出し"
DEFAULT_KEEP = 5          # 残す世代数
DEFAULT_NOTIFY_DAYS = 7   # この日数書き出せていなければ通知

KIND_LABEL = {
    "snap": "Snap",
    "apt": "apt",
    "flatpak": "Flatpak",
    "github": "GitHub",
    "deb-local": "DEBファイル",
}

# Snap の「土台」部品（アプリではないので書き出さない）
SNAP_SKIP_NOTES = ("base", "snapd", "core", "gadget", "kernel")
SNAP_SKIP_NAMES = ("bare", "snapd", "snap-store", "snapd-desktop-integration",
                   "firmware-updater", "desktop-security-center",
                   "prompting-client", "gtk-common-themes",
                   "hunspell-dictionaries")
# ほかの Snap の部品として自動で入るもの（gnome-46-2404, kf6-core24, mesa-2404 など）
SNAP_SKIP_RE = re.compile(
    r"^(gnome-(\d|core)|kf\d-core|mesa-|ffmpeg-\d|lxqt-support|qt\d+-core|"
    r"kde-(frameworks|qt)|gtk\d?-common|wine-platform|core-|cups-|pipewire-)")

# apt で「自分で入れた」とみなさないもの（カーネルなど）
APT_SKIP_PREFIX = (# カーネルや起動の部品（新しい Ubuntu では版が変わる）
                   "linux-", "grub-", "shim-", "efibootmgr",
                   # インストーラーが入れる中国語・韓国語などの入力の部品
                   "ibus-table-", "ibus-chewing", "ibus-libpinyin", "ibus-hangul",
                   "ibus-unikey", "ibus-m17n", "libchewing", "libpinyin",
                   "libopencc", "libm17n", "m17n-db", "libmarisa", "libotf",
                   # 言語の設定で自動的に入るもの
                   "language-pack-", "libreoffice-l10n-", "libreoffice-help-",
                   "hunspell-", "hyphen-", "mythes-", "gnome-user-docs-",
                   "firefox-locale-", "thunderbird-locale-")

# Ubuntu の標準パッケージの元になるメタパッケージ
STANDARD_METAS = ("ubuntu-desktop", "ubuntu-desktop-minimal", "ubuntu-minimal",
                  "ubuntu-standard", "ubuntu-server", "ubuntu-server-minimal")

# ---- インストール前後の作業（パッケージごと）
# root で、インストールの前に実行するもの
PRE_ROOT = {
    ("apt", "ubuntu-restricted-extras"): [
        "echo ttf-mscorefonts-installer msttcorefonts/accepted-mscorefonts-eula"
        " select true | debconf-set-selections",
    ],
}
# root で、インストールに成功した後に実行するもの
POST_ROOT = {
    ("apt", "flatpak"): [
        "flatpak remote-add --if-not-exists flathub "
        "https://dl.flathub.org/repo/flathub.flatpakrepo",
    ],
}
# 自分（ユーザー）の設定として、全部終わった後に行うもの
POST_USER = {
    ("apt", "ibus-mozc"): "mozc_input",
}
POST_USER_LABEL = {
    "mozc_input": "Mozc を入力ソースに追加",
}


# ------------------------------------------------------------------ 設定
def load_config():
    try:
        with open(CONFIG_PATH, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def save_config(cfg):
    os.makedirs(CONFIG_DIR, exist_ok=True)
    tmp = CONFIG_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=2)
    os.replace(tmp, CONFIG_PATH)


# ---------------------------------------------------------------- 調べる処理
def run(cmd, timeout=120):
    """コマンドを実行して標準出力を返す。無いコマンドなら空文字。"""
    if shutil.which(cmd[0]) is None:
        return ""
    try:
        # 日本語環境だと apt の表示が翻訳されて読み取れないので英語表示で動かす
        env = dict(os.environ, LC_ALL="C.UTF-8", LANG="C.UTF-8", LANGUAGE="")
        r = subprocess.run(cmd, capture_output=True, text=True,
                           timeout=timeout, env=env)
        return r.stdout
    except Exception:
        return ""


GITHUB_RE = re.compile(r"github\.com[/:]([\w.-]+)/([\w.-]+)")


def parse_github(text):
    """'https://github.com/owner/repo' や 'owner/repo' から 'owner/repo' を取り出す。"""
    text = (text or "").strip()
    m = GITHUB_RE.search(text)
    if m:
        repo = m.group(2)
        if repo.endswith(".git"):
            repo = repo[:-4]
        return f"{m.group(1)}/{repo}"
    if re.fullmatch(r"([\w.-]+)/([\w.-]+)", text):
        return text
    return ""


def list_snaps():
    """[(name, channel, classic)] を返す。"""
    out = run(["snap", "list"])
    result = []
    for line in out.splitlines()[1:]:
        cols = line.split()
        if len(cols) < 6:
            continue
        name, tracking, notes = cols[0], cols[3], cols[5]
        if name in SNAP_SKIP_NAMES or SNAP_SKIP_RE.match(name):
            continue
        if any(n in notes.split(",") for n in SNAP_SKIP_NOTES):
            continue
        channel = tracking if tracking not in ("-", "") else ""
        result.append((name, channel, "classic" in notes))
    return result


def installed_snap_names():
    out = run(["snap", "list"])
    return {l.split()[0] for l in out.splitlines()[1:] if l.split()}


def initial_packages():
    """Ubuntu を入れた直後から入っていたパッケージ名の集合。"""
    names = set()
    try:
        with gzip.open("/var/log/installer/initial-status.gz", "rt",
                       errors="ignore") as f:
            for line in f:
                if line.startswith("Package: "):
                    names.add(line[9:].strip())
    except Exception:
        pass
    return names


def local_deb_packages():
    """どのリポジトリにも無い（DEBファイルから入れた）パッケージ名。"""
    out = run(["apt", "list", "--installed"])
    names = set()
    for line in out.splitlines():
        if "local]" in line and "/" in line:
            names.add(line.split("/")[0])
    return names


def standard_packages():
    """Ubuntu に最初から入っている（標準の）パッケージ名の集合。
    ubuntu-desktop などのメタパッケージがたどる依存関係と、
    優先度が required / important / standard のものを集める。"""
    names = set()
    out = run(["dpkg-query", "-W",
               "-f=${Package} ${Priority} ${db:Status-Status}\n"])
    installed = set()
    for line in out.splitlines():
        cols = line.split()
        if len(cols) == 3 and cols[2] == "installed":
            installed.add(cols[0])
            if cols[1] in ("required", "important", "standard"):
                names.add(cols[0])
    metas = [m for m in STANDARD_METAS if m in installed]
    if metas:
        out = run(["apt-cache", "depends", "--recurse", "--installed",
                   "--no-suggests", "--no-conflicts", "--no-breaks",
                   "--no-replaces", "--no-enhances"] + metas, timeout=300)
        for line in out.splitlines():
            if line and not line[0].isspace() and not line.startswith("<"):
                names.add(line.strip())
    return names


def list_apt():
    """自分で入れた apt パッケージ: (repo_pkgs, local_pkgs, filtered)"""
    manual = set(run(["apt-mark", "showmanual"]).split())
    initial = initial_packages()
    std = standard_packages()
    mine = {p for p in manual - initial - std
            if not p.startswith(APT_SKIP_PREFIX)}
    local = local_deb_packages()
    # DEB ファイルから入れたものは、標準と重なっても残す
    local_mine = {p for p in manual & local
                  if not p.startswith(APT_SKIP_PREFIX)}
    return (sorted(mine - local), sorted(local_mine),
            bool(initial or std))


def deb_homepage(name):
    return run(["dpkg-query", "-W", "-f=${Homepage}", name]).strip()


def installed_dpkg_names():
    out = run(["dpkg-query", "-W", "-f=${Package} ${db:Status-Status}\n"])
    return {l.split()[0] for l in out.splitlines() if l.endswith(" installed")}


def list_flatpaks():
    """[(app_id, origin)]"""
    out = run(["flatpak", "list", "--app", "--columns=application,origin"])
    result = []
    for line in out.splitlines():
        cols = line.split()
        if len(cols) >= 2 and "." in cols[0]:
            result.append((cols[0], cols[1]))
    return result


def installed_sets():
    return (installed_snap_names(), installed_dpkg_names(),
            {a for a, _ in list_flatpaks()})


def is_installed(it, inst):
    inst_snap, inst_dpkg, inst_flat = inst
    kind, name = it["kind"], it["name"]
    return ((kind == "snap" and name in inst_snap) or
            (kind in ("apt", "github", "deb-local") and name in inst_dpkg) or
            (kind == "flatpak" and name in inst_flat))


def os_name():
    try:
        with open("/etc/os-release", encoding="utf-8") as f:
            for line in f:
                if line.startswith("PRETTY_NAME="):
                    return line.split("=", 1)[1].strip().strip('"')
    except Exception:
        pass
    return "不明"


def os_release():
    info = {}
    try:
        with open("/etc/os-release", encoding="utf-8") as f:
            for line in f:
                if "=" in line:
                    k, v = line.rstrip("\n").split("=", 1)
                    info[k] = v.strip().strip('"')
    except Exception:
        pass
    return info


def os_codename():
    """Ubuntu の版の名前。Linux Mint・KDE neon などでは、もとになった
    Ubuntu の名前（UBUNTU_CODENAME）を返す（PPA はこちらを使うため）。"""
    info = os_release()
    return info.get("UBUNTU_CODENAME") or info.get("VERSION_CODENAME", "")


def current_desktop():
    """gnome / kde / cinnamon / mate / xfce / other"""
    d = os.environ.get("XDG_CURRENT_DESKTOP", "").lower()
    for key, name in (("gnome", "gnome"), ("ubuntu", "gnome"), ("kde", "kde"),
                      ("cinnamon", "cinnamon"), ("mate", "mate"),
                      ("xfce", "xfce"), ("unity", "gnome")):
        if key in d:
            return name
    return "other"


DESKTOP_NAME = {"gnome": "GNOME", "kde": "KDE Plasma", "cinnamon": "Cinnamon",
                "mate": "MATE", "xfce": "Xfce", "other": "そのほか"}


def snap_available():
    return shutil.which("snap") is not None


# Snap が使えないディストリ（Linux Mint など）で使う Flatpak 版
SNAP_TO_FLATPAK = {
    "vlc": "org.videolan.VLC", "code": "com.visualstudio.code",
    "discord": "com.discordapp.Discord", "spotify": "com.spotify.Client",
    "chromium": "org.chromium.Chromium", "thunderbird": "org.mozilla.Thunderbird",
    "firefox": "org.mozilla.firefox", "telegram-desktop": "org.telegram.desktop",
    "zoom-client": "us.zoom.Zoom", "obsidian": "md.obsidian.Obsidian",
    "blender": "org.blender.Blender", "krita": "org.kde.krita",
    "digikam": "org.kde.digikam", "audacity": "org.audacityteam.Audacity",
    "android-studio": "com.google.AndroidStudio", "gimp": "org.gimp.GIMP",
    "inkscape": "org.inkscape.Inkscape",
    "onlyoffice-desktopeditors": "org.onlyoffice.desktopeditors",
    "pinta": "com.github.PintaProject.Pinta", "shotcut": "org.shotcut.Shotcut",
    "supertuxkart": "net.supertuxkart.SuperTuxKart",
    "slack": "com.slack.Slack", "postman": "com.getpostman.Postman",
    "steam": "com.valvesoftware.Steam", "dosbox-x": "com.dosbox_x.DOSBox-X",
    "kdenlive": "org.kde.kdenlive", "handbrake": "fr.handbrake.ghb",
    "obs-studio": "com.obsproject.Studio", "libreoffice": "org.libreoffice.LibreOffice",
    "bitwarden": "com.bitwarden.desktop", "signal-desktop": "org.signal.Signal",
    "skype": "com.skype.Client", "teams-for-linux": "com.github.IsmaelMartinez.teams_for_linux",
    "duckstation-gpl": "org.duckstation.DuckStation",
    "retroarch": "org.libretro.RetroArch", "mame": "org.mamedev.MAME",
}
# Snap 専用の土台・ストアなど（入れ直す必要がないもの）
SNAP_ONLY = {"snap-store", "snapd-desktop-integration", "firmware-updater",
             "desktop-security-center", "prompting-client"}


def adapt_for_system(items):
    """今のパソコンで使えない入れ方を、使える入れ方に置きかえる。
    (items, 置きかえた数, 使えない数)"""
    if snap_available():
        return items, 0, 0
    have = {(i["kind"], i["name"]) for i in items}
    out, conv, bad = [], 0, 0
    for it in items:
        if it["kind"] != "snap":
            out.append(it)
            continue
        if it["name"] in SNAP_ONLY:
            continue
        fid = SNAP_TO_FLATPAK.get(it["name"])
        if fid:
            if ("flatpak", fid) not in have:
                new = {k: v for k, v in it.items()
                       if k not in ("kind", "name", "channel", "classic")}
                new.update({"kind": "flatpak", "name": fid, "origin": "flathub",
                            "from_snap": it["name"]})
                out.append(new)
                have.add(("flatpak", fid))
            conv += 1
        else:
            it = dict(it)
            it["unavailable"] = ("このディストリでは Snap が使えません"
                                 "（Flatpak 版が見つかりません）")
            out.append(it)
            bad += 1
    return out, conv, bad


def collect_items():
    """今のパソコンのアプリ一覧。GitHub の場所は設定ファイルの記録も使う。"""
    gh_map = load_config().get("github_map", {})
    items = []
    for name, channel, classic in list_snaps():
        items.append({"kind": "snap", "name": name,
                      "channel": channel, "classic": classic})
    repo, local, filtered = list_apt()
    for name in repo:
        items.append({"kind": "apt", "name": name})
    for name in local:
        gh = gh_map.get(name) or parse_github(deb_homepage(name))
        if gh:
            items.append({"kind": "github", "name": name, "repo": gh})
        else:
            items.append({"kind": "deb-local", "name": name})
    for app_id, origin in list_flatpaks():
        items.append({"kind": "flatpak", "name": app_id, "origin": origin})
    return items, filtered


def load_catalog():
    """カタログを読む。窓シリーズ（GitHub）のパッケージ名は GitHub に問い合わせる。
    (items, 名前を調べられなかったものの表示名) を返す。"""
    with open(CATALOG_PATH, encoding="utf-8") as f:
        data = json.load(f)
    items = [i for i in data["items"] if i.get("kind") in KIND_LABEL]
    auto = data.get("auto_series")
    if auto:
        items += discover_series(auto, {i.get("repo", "").lower() for i in items})
    items, missing = resolve_github_names(items)
    return [i for i in items if i.get("name")], missing


def github_user_repos(user, timeout=8):
    """GitHub の作者の公開リポジトリ（1日1回だけ問い合わせて覚えておく）。"""
    cfg = load_config()
    cache = cfg.get("series_cache", {})
    now = datetime.datetime.now().timestamp()
    if cache.get("user") == user and now - cache.get("time", 0) < 86400:
        return cache.get("repos", [])
    req = urllib.request.Request(
        f"https://api.github.com/users/{user}/repos?per_page=100&type=owner",
        headers={"Accept": "application/vnd.github+json",
                 "User-Agent": "yomigaeri-mado"})
    try:
        data = json.load(urllib.request.urlopen(req, timeout=timeout))
    except Exception:
        return cache.get("repos", [])
    repos = [{"full_name": r["full_name"], "description": r.get("description") or ""}
             for r in data if not r.get("fork") and not r.get("archived")
             and not r.get("private")]
    cfg = load_config()
    cfg["series_cache"] = {"user": user, "time": now, "repos": repos}
    save_config(cfg)
    return repos


def discover_series(auto, known):
    """カタログにまだ書いていない窓シリーズを、GitHub から見つけて項目にする。"""
    out = []
    for r in github_user_repos(auto["user"]):
        if r["full_name"].lower() in known:
            continue
        desc = r["description"]
        m = re.match(r"\s*([^：:]{1,30})[：:]\s*(.*)", desc)
        label, rest = (m.group(1).strip(), m.group(2).strip()) if m else \
            (r["full_name"].split("/")[1], desc)
        out.append({"kind": "github", "repo": r["full_name"], "label": label,
                    "desc": rest, "category": auto["category"],
                    "sets": [auto["set"]], "auto": True})
    return out


def github_deb_package(repo, timeout=8):
    """GitHub の最新リリースに付いている DEB から、パッケージ名を調べる。"""
    req = urllib.request.Request(
        f"https://api.github.com/repos/{repo}/releases/latest",
        headers={"Accept": "application/vnd.github+json",
                 "User-Agent": "yomigaeri-mado"})
    try:
        data = json.load(urllib.request.urlopen(req, timeout=timeout))
    except Exception:
        return ""
    for a in data.get("assets", []):
        if a.get("name", "").endswith(".deb"):
            return a["name"].split("_")[0]
    return ""


def resolve_github_names(items):
    """name のない GitHub の項目に、パッケージ名を入れる（覚えておいて次から使う）。"""
    need = [i for i in items if i["kind"] == "github" and not i.get("name")]
    if not need:
        return items, []
    cfg = load_config()
    cache = cfg.setdefault("pkg_cache", {})
    todo = sorted({i["repo"] for i in need if i["repo"] not in cache})
    if todo:
        with ThreadPoolExecutor(max_workers=8) as ex:
            for repo, pkg in zip(todo, ex.map(github_deb_package, todo)):
                if pkg:
                    cache[repo] = pkg
        save_config(cfg)
    missing = []
    for i in need:
        pkg = cache.get(i["repo"])
        if pkg:
            i["name"] = pkg
        elif not i.get("auto"):      # 自動で見つけたものは、DEB がなければ黙って外す
            missing.append(i.get("label") or i["repo"])
    return items, missing


# ------------------------------------------------- 追加の入手先（PPA など）
SOURCES_DIR = "/etc/apt/sources.list.d"
TRUSTED_DIR = "/etc/apt/trusted.gpg.d"


def collect_repos():
    """Ubuntu 標準以外の入手先の登録ファイルと、その鍵を集める。"""
    repos = []
    try:
        names = sorted(os.listdir(SOURCES_DIR))
    except Exception:
        names = []
    for fn in names:
        if not fn.endswith((".list", ".sources")) or fn.startswith("ubuntu"):
            continue
        path = os.path.join(SOURCES_DIR, fn)
        try:
            with open(path, encoding="utf-8", errors="replace") as f:
                content = f.read()
        except Exception:
            continue
        active = [l for l in content.splitlines()
                  if l.strip() and not l.lstrip().startswith("#")]
        if not active:
            continue
        keys = {}
        for m in re.finditer(r"signed-by\s*[=:]\s*(/[^\s\]]+)", content, re.I):
            kp = m.group(1)
            if os.path.isfile(kp) and "ubuntu-archive" not in kp:
                try:
                    with open(kp, "rb") as f:
                        keys[kp] = base64.b64encode(f.read()).decode()
                except Exception:
                    pass
        repos.append({"file": fn, "content": content, "keys": keys})
    # 古い方式の鍵（trusted.gpg.d）
    loose = {}
    try:
        for fn in sorted(os.listdir(TRUSTED_DIR)):
            if fn.startswith("ubuntu-keyring") or \
                    not fn.endswith((".gpg", ".asc")):
                continue
            kp = os.path.join(TRUSTED_DIR, fn)
            with open(kp, "rb") as f:
                loose[kp] = base64.b64encode(f.read()).decode()
    except Exception:
        pass
    if loose and repos:
        repos.append({"file": "", "content": "", "keys": loose})
    return repos


def repo_label(r):
    """登録ファイルから、人が読める名前（URL）を取り出す。"""
    m = re.search(r"(?:^deb\s+(?:\[[^\]]*\]\s+)?|^URIs:\s*)(\S+)",
                  r.get("content", ""), re.M)
    return m.group(1) if m else r.get("file", "")


# ---------------------------------------------- デスクトップの設定（dconf）
# (表示名, [まるごと保存するフォルダ], [1つずつ保存するキー])
DESKTOP_GROUPS = [
    ("壁紙とロック画面", ["/org/gnome/desktop/background/",
                     "/org/gnome/desktop/screensaver/"], []),
    ("ドックに並べたアプリ", [], ["/org/gnome/shell/favorite-apps"]),
    ("ドックの設定", ["/org/gnome/shell/extensions/dash-to-dock/"], []),
    ("見た目（テーマ・ダーク・フォント・文字の大きさ）",
     ["/org/gnome/desktop/interface/"], []),
    ("キーボードショートカット",
     ["/org/gnome/desktop/wm/keybindings/", "/org/gnome/shell/keybindings/",
      "/org/gnome/settings-daemon/plugins/media-keys/"], []),
    ("入力ソース", ["/org/gnome/desktop/input-sources/"], []),
    ("マウス・タッチパッド", ["/org/gnome/desktop/peripherals/"], []),
    ("ウィンドウの動作", ["/org/gnome/desktop/wm/preferences/",
                    "/org/gnome/mutter/"], []),
    ("電源と画面オフ", ["/org/gnome/settings-daemon/plugins/power/",
                  "/org/gnome/desktop/session/"], []),
    ("夜間モード", ["/org/gnome/settings-daemon/plugins/color/"], []),
    ("ファイル（Nautilus）", ["/org/gnome/nautilus/"], []),
    ("端末", ["/org/gnome/terminal/"], []),
    ("GNOME 拡張機能のオン・オフ", [], ["/org/gnome/shell/enabled-extensions",
                                  "/org/gnome/shell/disabled-extensions"]),
    ("Cinnamon の設定（パネル・テーマ・ショートカット）", ["/org/cinnamon/"], []),
    ("Nemo（Cinnamon のファイル）", ["/org/nemo/"], []),
]
# 設定がどのデスクトップのものか（書いていないものは GNOME 用）
GROUP_DESKTOP = {"端末": "any",
                 "Cinnamon の設定（パネル・テーマ・ショートカット）": "cinnamon",
                 "Nemo（Cinnamon のファイル）": "cinnamon"}


def group_fits(label, desktop=None):
    want = GROUP_DESKTOP.get(label, "gnome")
    return want == "any" or want == (desktop or current_desktop())


def collect_desktop():
    """{表示名: {"dirs": {パス: dump}, "keys": {キー: 値}}}"""
    if shutil.which("dconf") is None:
        return {}
    groups = {}
    for label, dirs, keys in DESKTOP_GROUPS:
        g = {"dirs": {}, "keys": {}}
        for d in dirs:
            dump = run(["dconf", "dump", d]).strip()
            if dump:
                g["dirs"][d] = dump
        for k in keys:
            v = run(["dconf", "read", k]).strip()
            if v:
                g["keys"][k] = v
        if g["dirs"] or g["keys"]:
            groups[label] = g
    return groups


def wallpaper_files(groups):
    """壁紙・ロック画面に使っている、ホームフォルダ内の画像（ホームからの相対パス）。"""
    home = os.path.expanduser("~")
    out = []
    g = groups.get("壁紙とロック画面", {})
    for dump in g.get("dirs", {}).values():
        for m in re.finditer(r"'file://([^']+)'", dump):
            p = urllib_unquote(m.group(1))
            if p.startswith(home + "/") and os.path.isfile(p):
                rel = os.path.relpath(p, home)
                if rel not in out:
                    out.append(rel)
    return out


def urllib_unquote(s):
    from urllib.parse import unquote
    return unquote(s)


def restore_desktop(groups, labels, old_home=""):
    """選んだ設定を戻す。[(表示名, 成功, メッセージ)]"""
    home = os.path.expanduser("~")
    results = []
    for label in labels:
        g = groups.get(label)
        if not g:
            continue
        errs = []
        for d, dump in g.get("dirs", {}).items():
            if old_home and old_home != home:
                dump = dump.replace(old_home + "/", home + "/")
            r = subprocess.run(["dconf", "load", d], input=dump + "\n",
                               capture_output=True, text=True)
            if r.returncode:
                errs.append(r.stderr.strip())
        for k, v in g.get("keys", {}).items():
            r = subprocess.run(["dconf", "write", k, v],
                               capture_output=True, text=True)
            if r.returncode:
                errs.append(r.stderr.strip())
        results.append((label, not errs, "; ".join(errs)))
    return results


# ------------------------------------------------------- 個人データ
# (表示名, [ホームからの相対パス], 最初からオンにするか)
DATA_CANDIDATES = [
    ("Mozc の辞書と設定", [".mozc", ".config/mozc"], True),
    ("自分で入れたフォント", [".local/share/fonts", ".fonts"], True),
    ("自作のアプリ起動アイコン", [".local/share/applications"], True),
    ("自動起動の設定", [".config/autostart"], True),
    ("シェルの設定（.bashrc など）",
     [".bashrc", ".profile", ".bash_aliases", ".inputrc"], True),
    ("Git の設定", [".gitconfig"], True),
    ("よみがえり窓の設定", [".config/yomigaeri-mado"], True),
    ("KDE Plasma の設定（見た目・パネル・ショートカット）",
     [".config/kdeglobals", ".config/kwinrc", ".config/plasmarc",
      ".config/plasma-org.kde.plasma.desktop-appletsrc", ".config/plasmashellrc",
      ".config/kglobalshortcutsrc", ".config/khotkeysrc", ".config/kxkbrc",
      ".config/kcminputrc", ".config/dolphinrc", ".config/konsolerc",
      ".local/share/konsole"], True),
    ("fcitx5 の日本語入力の設定", [".config/fcitx5"], True),
]
WALLPAPER_LABEL = "壁紙の画像"
# この印のファイルがあるときだけ保存するもの（GNOME で Dolphin だけ使う場合など）
DATA_REQUIRES = {
    "KDE Plasma の設定（見た目・パネル・ショートカット）":
        ".config/plasma-org.kde.plasma.desktop-appletsrc",
}
# 安全のため、バックアップに入れないもの
DATA_FORBIDDEN = (".ssh", ".gnupg", ".local/share/keyrings", ".pki",
                  ".password-store", ".mozilla", ".config/google-chrome",
                  ".config/chromium", ".cache")


def data_forbidden(rel):
    rel = rel.strip("/")
    return any(rel == f or rel.startswith(f + "/") for f in DATA_FORBIDDEN)


def path_size(p):
    if os.path.isfile(p):
        return os.path.getsize(p)
    total = 0
    for root, _dirs, files in os.walk(p):
        for f in files:
            fp = os.path.join(root, f)
            if not os.path.islink(fp):
                try:
                    total += os.path.getsize(fp)
                except OSError:
                    pass
    return total


def human_size(n):
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024


def data_selection(cfg=None):
    """設定に従って、バックアップする個人データ [(表示名, [相対パス])]。
    実在するものだけ返す。"""
    cfg = cfg if cfg is not None else load_config()
    choice = cfg.get("data_choice", {})
    home = os.path.expanduser("~")
    out = []
    for label, rels, default in DATA_CANDIDATES:
        if not choice.get(label, default):
            continue
        need = DATA_REQUIRES.get(label)
        if need and not os.path.exists(os.path.join(home, need)):
            continue
        ex = [r for r in rels if os.path.exists(os.path.join(home, r))]
        if ex:
            out.append((label, ex))
    for rel in cfg.get("data_extra", []):
        if not data_forbidden(rel) and os.path.exists(os.path.join(home, rel)):
            out.append((rel, [rel]))
    return out


def companion_paths(list_path):
    """リストに付く「設定」と「データ」のファイル名。"""
    base = list_path[:-5] if list_path.endswith(".json") else list_path
    return base + "_設定.json", base + "_データ.tar.gz"


def export_extras(list_path, with_data=True):
    """デスクトップ設定と個人データを、リストの隣に書き出す。説明文を返す。"""
    settings_path, data_path = companion_paths(list_path)
    home = os.path.expanduser("~")
    groups = collect_desktop()
    data = data_selection() if with_data else []
    walls = wallpaper_files(groups) if with_data else []
    if walls:
        data.append((WALLPAPER_LABEL, walls))
    if with_data:
        chosen = set(load_config().get("app_data", []))
        for key, label, rels, _size in app_data_candidates():
            if key in chosen:
                data.append(("アプリのデータ：" + label, rels))
    index = []
    if data:
        tmp = data_path + ".tmp"
        with tarfile.open(tmp, "w:gz") as tar:
            for label, rels in data:
                for rel in rels:
                    add_app_data(tar, rel, home)
                index.append({"label": label, "paths": rels})
        os.replace(tmp, data_path)
    elif os.path.exists(data_path):
        os.remove(data_path)
    bookmarks = {}
    if with_data and load_config().get("data_choice", {}).get(BOOKMARK_LABEL, True):
        try:
            bookmarks = collect_bookmarks()
        except Exception:
            bookmarks = {}
    info = {"format": 1, "created": datetime.datetime.now()
            .isoformat(timespec="seconds"), "home": home,
            "desktop": groups, "data": index, "bookmarks": bookmarks,
            "data_file": os.path.basename(data_path) if index else ""}
    tmp = settings_path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(info, f, ensure_ascii=False, indent=2)
    os.replace(tmp, settings_path)
    size = human_size(os.path.getsize(data_path)) if index else "なし"
    return (f"デスクトップ設定 {len(groups)} 種類 / 個人データ {len(index)} 種類"
            f"（{size}）" + (f" / ブックマーク {len(bookmarks)} ブラウザ"
                            if bookmarks else ""))


def restore_data(data_path, labels, index):
    """選んだ個人データをホームフォルダに戻す（同じ名前は上書き）。"""
    home = os.path.expanduser("~")
    want = [p for e in index if e["label"] in labels for p in e["paths"]]
    if not want:
        return 0
    n = 0
    with tarfile.open(data_path, "r:gz") as tar:
        members = [m for m in tar.getmembers()
                   if any(m.name == p or m.name.startswith(p.rstrip("/") + "/")
                          for p in want)]
        skipped = set()
        for m in members:
            target_home = home
            name = m.name
            mm = re.match(r"(snap/[^/]+)/current(/.*)?$", name)
            if mm:
                # Snap の current は、今の版のフォルダに戻す
                cur = os.path.join(home, mm.group(1), "current")
                if not os.path.exists(cur):
                    skipped.add(mm.group(1).split("/")[1])
                    continue
                real = os.path.realpath(cur)
                if not mm.group(2):
                    continue
                m.name = mm.group(2).lstrip("/")
                target_home = real
            try:
                tar.extract(m, target_home, filter="data")
            except TypeError:      # 古い Python
                tar.extract(m, target_home)
            n += 1
    restore_data.skipped = sorted(skipped)
    return n


# ------------------------------------------------ 新しい Ubuntu への引っ越し
def migrate_repo(r, old, new):
    """入手先の登録に書かれた古い版の名前（例: noble）を、今の版の名前に直す。"""
    if not old or not new or old == new or not r.get("content"):
        return r
    r = dict(r)
    r["content"] = re.sub(rf"\b{re.escape(old)}\b", new, r["content"])
    return r


def repo_sources(content):
    """登録ファイルから [(URL, 版の名前)] を取り出す（1行形式と deb822 形式）。"""
    out = []
    for line in content.splitlines():
        m = re.match(r"\s*deb\s+(?:\[[^\]]*\]\s+)?(\S+)\s+(\S+)", line)
        if m:
            out.append((m.group(1), m.group(2)))
    uris = re.findall(r"^URIs:\s*(.+)$", content, re.M)
    suites = re.findall(r"^Suites:\s*(.+)$", content, re.M)
    for u, su in zip(uris, suites):
        for uu in u.split():
            for ss in su.split():
                out.append((uu, ss))
    return out


def check_repo(r, timeout=8):
    """入手先がこの版の Ubuntu で使えるか、ネットで確かめる。
    (True=使える / False=使えない / None=確かめられなかった, 理由)"""
    import urllib.request
    srcs = repo_sources(r.get("content", ""))
    if not srcs:
        return True, ""
    for uri, suite in srcs:
        if suite.endswith("/"):        # フラット形式
            url = uri.rstrip("/") + "/" + suite + "Release"
        else:
            url = uri.rstrip("/") + f"/dists/{suite}/Release"
        try:
            req = urllib.request.Request(url, method="HEAD",
                                         headers={"User-Agent": "yomigaeri-mado"})
            urllib.request.urlopen(req, timeout=timeout)
        except Exception as e:
            code = getattr(e, "code", None)
            if code == 404:
                return False, f"この版（{suite}）向けがまだありません"
            return None, "確かめられませんでした"
    return True, ""


# ------------------------------------------------ アプリごとのデータ
# パスワードなどが入っているので保存しないアプリ
APPDATA_FORBIDDEN = ("firefox", "chromium", "brave", "opera", "vivaldi",
                     "org.mozilla.firefox", "com.google.Chrome",
                     "org.chromium.Chromium", "com.brave.Browser",
                     "com.opera.Opera", "com.vivaldi.Vivaldi",
                     "com.microsoft.Edge", "microsoft-edge")
APPDATA_CAUTION = ("thunderbird", "org.mozilla.Thunderbird", "discord",
                   "com.discordapp.Discord", "telegram-desktop",
                   "org.telegram.desktop", "slack", "com.slack.Slack")


def app_data_candidates():
    """データのある Snap / Flatpak アプリ: [(キー, 表示名, 相対パス一覧, 大きさ)]"""
    home = os.path.expanduser("~")
    out = []
    snapdir = os.path.join(home, "snap")
    if os.path.isdir(snapdir):
        for name in sorted(os.listdir(snapdir)):
            if name in APPDATA_FORBIDDEN or name in SNAP_SKIP_NAMES:
                continue
            base = os.path.join(snapdir, name)
            rels = []
            if os.path.isdir(os.path.join(base, "current")):
                rels.append(f"snap/{name}/current")
            if os.path.isdir(os.path.join(base, "common")) and \
                    os.listdir(os.path.join(base, "common")):
                rels.append(f"snap/{name}/common")
            if rels:
                size = sum(path_size(os.path.realpath(os.path.join(home, r)))
                           for r in rels)
                if size:
                    out.append((f"snap:{name}", f"{name}（Snap）", rels, size))
    vardir = os.path.join(home, ".var", "app")
    if os.path.isdir(vardir):
        for app_id in sorted(os.listdir(vardir)):
            if app_id in APPDATA_FORBIDDEN:
                continue
            rel = f".var/app/{app_id}"
            size = path_size(os.path.join(home, rel))
            if size:
                out.append((f"flatpak:{app_id}", f"{app_id}（Flatpak）", [rel], size))
    return out


def add_app_data(tar, rel, home):
    """Snap の current は実体（版ごとのフォルダ）を current という名前で入れる。"""
    full = os.path.join(home, rel)
    if rel.startswith("snap/") and rel.endswith("/current"):
        tar.add(os.path.realpath(full), arcname=rel)
    else:
        tar.add(full, arcname=rel)


# ------------------------------------------------ 世代管理
def archive_previous(folder, list_name, keep):
    """上書きする前に、今あるリスト一式を「過去の書き出し」に移す。"""
    path = os.path.join(folder, list_name)
    if not os.path.exists(path):
        return
    try:
        with open(path, encoding="utf-8") as f:
            created = json.load(f).get("created", "")
        stamp = re.sub(r"[^0-9]", "", created)[:14]
        if len(stamp) < 14:
            raise ValueError
    except Exception:
        stamp = datetime.datetime.now().strftime("%Y%m%d%H%M%S")
    label = (f"{stamp[:4]}-{stamp[4:6]}-{stamp[6:8]}_"
             f"{stamp[8:10]}{stamp[10:12]}{stamp[12:14]}")
    dest = os.path.join(folder, ARCHIVE_DIR, label)
    os.makedirs(dest, exist_ok=True)
    settings_path, data_path = companion_paths(path)
    for p in (path, settings_path, data_path):
        if os.path.exists(p):
            shutil.copy2(p, os.path.join(dest, os.path.basename(p)))
    # 古いものを消す
    arch = os.path.join(folder, ARCHIVE_DIR)
    gens = sorted(d for d in os.listdir(arch)
                  if os.path.isdir(os.path.join(arch, d)))
    for old in gens[:-keep] if keep > 0 else gens:
        shutil.rmtree(os.path.join(arch, old), ignore_errors=True)


def list_generations(list_path):
    """[(表示名, パス)]：いちばん新しいものと、過去の書き出し。"""
    folder = os.path.dirname(os.path.abspath(list_path))
    name = os.path.basename(list_path)
    # 過去の書き出しの中を開いている場合は、その上のフォルダを基準にする
    if os.path.basename(os.path.dirname(folder)) == ARCHIVE_DIR:
        folder = os.path.dirname(os.path.dirname(folder))
    out = []
    latest = os.path.join(folder, name)
    if os.path.exists(latest):
        out.append(("いちばん新しい書き出し", latest))
    arch = os.path.join(folder, ARCHIVE_DIR)
    if os.path.isdir(arch):
        for d in sorted(os.listdir(arch), reverse=True):
            p = os.path.join(arch, d, name)
            if os.path.exists(p):
                m = re.match(r"(\d{4})-(\d\d)-(\d\d)_(\d\d)(\d\d)(\d\d)?", d)
                label = (f"{m.group(1)}/{m.group(2)}/{m.group(3)} "
                         f"{m.group(4)}:{m.group(5)}" if m else d)
                out.append((label + " の書き出し", p))
    return out


# ------------------------------------------------ 書き出せていないときの通知
def notify(title, body):
    if shutil.which("notify-send"):
        subprocess.run(["notify-send", "-a", APP_NAME, "-i", "dialog-warning",
                        title, body], capture_output=True)


def stale_days(cfg=None):
    """最後に自動書き出しが成功してから何日たったか（まだなら None）。"""
    cfg = cfg if cfg is not None else load_config()
    last = cfg.get("last_success")
    if not last:
        return None
    try:
        t = datetime.datetime.fromisoformat(last)
    except Exception:
        return None
    return (datetime.datetime.now() - t).days


# ------------------------------------------------ 前回との違い
def diff_items(old_items, new_items):
    key = lambda i: (i["kind"] if i["kind"] != "deb-local" else "github", i["name"])
    old = {key(i): i for i in old_items}
    new = {key(i): i for i in new_items}
    added = [new[k] for k in sorted(set(new) - set(old))]
    removed = [old[k] for k in sorted(set(old) - set(new))]
    return added, removed


# ------------------------------------------------ お試しモード
def preview_report(items_todo, repos, settings_path, data_path,
                   old_codename=""):
    """何も変えずに、戻したときに起きることをまとめる（HTML）。"""
    home = os.path.expanduser("~")
    h = ["<h3>お試し：戻すと、こうなります（まだ何も変えていません）</h3>"]
    # アプリ
    h.append(f"<b>① 入るアプリ：{len(items_todo)} 個</b><br>")
    by = {}
    for it in items_todo:
        by.setdefault(KIND_LABEL.get(it["kind"], it["kind"]), []).append(it["name"])
    for k, names in by.items():
        h.append(f"　{k}：" + "、".join(names) + "<br>")
    # 入手先
    if repos:
        cur = os_codename()
        h.append("<br><b>追加の入手先</b><br>")
        if old_codename and cur and old_codename != cur:
            h.append(f"　※書き出したときの Ubuntu（{old_codename}）と今の Ubuntu（{cur}）が"
                     "違うので、版の名前を直して登録します<br>")
        for r in repos:
            if not r.get("file"):
                continue
            ok, why = check_repo(r)
            mark = {True: "✓", False: "✗", None: "？"}[ok]
            note = {True: "", False: f"（{why}。登録しません）",
                    None: f"（{why}。そのまま登録します）"}[ok]
            h.append(f"　{mark} {repo_label(r)}{note}<br>")
    # 設定とデータ
    if os.path.exists(settings_path):
        with open(settings_path, encoding="utf-8") as f:
            info = json.load(f)
        old_home = info.get("home", "")
        now = collect_desktop()
        h.append("<br><b>② デスクトップの設定</b><br>")
        for label, g in info.get("desktop", {}).items():
            same = True
            cur = now.get(label, {})
            for d, dump in g.get("dirs", {}).items():
                if old_home and old_home != home:
                    dump = dump.replace(old_home + "/", home + "/")
                if dump.strip() != cur.get("dirs", {}).get(d, "").strip():
                    same = False
            for k, v in g.get("keys", {}).items():
                if v.strip() != cur.get("keys", {}).get(k, "").strip():
                    same = False
            h.append(f"　{'（今と同じ）' if same else '変わる：'} {label}<br>")
        if info.get("data") and os.path.exists(data_path):
            h.append("<br><b>② 個人データ</b><br>")
            with tarfile.open(data_path, "r:gz") as tar:
                names = [m for m in tar.getmembers() if m.isfile()]
            for e in info["data"]:
                mine = [m for m in names if any(
                    m.name == p or m.name.startswith(p.rstrip("/") + "/")
                    for p in e["paths"])]
                over = sum(1 for m in mine
                           if os.path.exists(os.path.join(home, m.name)))
                h.append(f"　{e['label']}：{len(mine)} 個のファイル"
                         + (f"（うち {over} 個は今あるものを上書き）" if over else "（すべて新しく置く）")
                         + "<br>")
    else:
        h.append("<br>② 設定とデータ：保存されていません<br>")
    return "".join(h)


# ------------------------------------------------- ブラウザのブックマーク
BOOKMARK_LABEL = "ブラウザのブックマーク"
FIREFOX_ROOTS = ["~/snap/firefox/common/.mozilla/firefox", "~/.mozilla/firefox",
                 "~/.var/app/org.mozilla.firefox/.mozilla/firefox"]
# (表示名, [プロフィールの場所], [動いているか調べるプロセス名])
CHROME_LIKE = [
    ("Google Chrome", ["~/.config/google-chrome/Default"], ["chrome"]),
    ("Chromium", ["~/snap/chromium/common/chromium/Default",
                  "~/.config/chromium/Default"], ["chromium", "chrome"]),
    ("Microsoft Edge", ["~/.config/microsoft-edge/Default"], ["msedge"]),
    ("Brave", ["~/.config/BraveSoftware/Brave-Browser/Default"], ["brave"]),
]
FIREFOX_ROOT_TITLES = {"toolbar_____": "ブックマークツールバー",
                       "menu________": "ブックマークメニュー",
                       "unfiled_____": "他のブックマーク",
                       "mobile______": "モバイルのブックマーク"}


def firefox_profile():
    """いちばん最近使った Firefox のプロフィールのフォルダ。"""
    best, best_t = "", 0
    for root in FIREFOX_ROOTS:
        root = os.path.expanduser(root)
        if not os.path.isdir(root):
            continue
        for d in os.listdir(root):
            pl = os.path.join(root, d, "places.sqlite")
            if os.path.isfile(pl) and os.path.getmtime(pl) > best_t:
                best, best_t = os.path.join(root, d), os.path.getmtime(pl)
    return best


def _html_doc(body_lines):
    return "\n".join([
        "<!DOCTYPE NETSCAPE-Bookmark-file-1>",
        '<META HTTP-EQUIV="Content-Type" CONTENT="text/html; charset=UTF-8">',
        "<TITLE>Bookmarks</TITLE>", "<H1>Bookmarks</H1>", "<DL><p>"]
        + body_lines + ["</DL><p>", ""])


def firefox_bookmarks_html(profile):
    """Firefox のブックマークを、どのブラウザでも読み込める HTML にする。(html, 件数)"""
    tmp = tempfile.mkdtemp(prefix="yomigaeri_ff_")
    try:
        for ext in ("", "-wal"):
            src = os.path.join(profile, "places.sqlite" + ext)
            if os.path.exists(src):
                shutil.copy2(src, os.path.join(tmp, "places.sqlite" + ext))
        con = sqlite3.connect(os.path.join(tmp, "places.sqlite"))
        rows = con.execute(
            "SELECT b.id, b.parent, b.type, b.title, p.url, b.position, b.guid "
            "FROM moz_bookmarks b LEFT JOIN moz_places p ON b.fk = p.id").fetchall()
        con.close()
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    kids = {}
    for r in rows:
        kids.setdefault(r[1], []).append(r)
    for v in kids.values():
        v.sort(key=lambda r: r[5] or 0)
    count = 0

    def walk(pid, depth):
        nonlocal count
        out = []
        pad = "    " * depth
        for rid, _p, typ, title, url, _pos, _g in kids.get(pid, []):
            if typ == 1 and url and not url.startswith("place:"):
                out.append(f'{pad}<DT><A HREF="{html_escape(url)}">'
                           f'{html_escape(title or url)}</A>')
                count += 1
            elif typ == 2:
                sub = walk(rid, depth + 1)
                if sub:
                    out += [f"{pad}<DT><H3>{html_escape(title or '')}</H3>",
                            f"{pad}<DL><p>"] + sub + [f"{pad}</DL><p>"]
        return out

    body = []
    roots = {r[6]: r[0] for r in rows}
    for guid, name in FIREFOX_ROOT_TITLES.items():
        if guid not in roots:
            continue
        sub = walk(roots[guid], 2)
        if sub:
            attr = ' PERSONAL_TOOLBAR_FOLDER="true"' if guid == "toolbar_____" else ""
            body += [f"    <DT><H3{attr}>{name}</H3>", "    <DL><p>"] + sub + \
                ["    </DL><p>"]
    return _html_doc(body), count


def chrome_bookmarks_html(data):
    """Chrome 系の Bookmarks（JSON）を HTML にする。(html, 件数)"""
    count = 0

    def walk(node, depth):
        nonlocal count
        out = []
        pad = "    " * depth
        for c in node.get("children", []):
            if c.get("type") == "url":
                out.append(f'{pad}<DT><A HREF="{html_escape(c.get("url", ""))}">'
                           f'{html_escape(c.get("name", ""))}</A>')
                count += 1
            elif c.get("type") == "folder":
                sub = walk(c, depth + 1)
                if sub:
                    out += [f"{pad}<DT><H3>{html_escape(c.get('name', ''))}</H3>",
                            f"{pad}<DL><p>"] + sub + [f"{pad}</DL><p>"]
        return out

    body = []
    for key, name in (("bookmark_bar", "ブックマーク バー"),
                      ("other", "その他のブックマーク"),
                      ("synced", "モバイルのブックマーク")):
        node = data.get("roots", {}).get(key)
        if node:
            sub = walk(node, 2)
            if sub:
                attr = ' PERSONAL_TOOLBAR_FOLDER="true"' if key == "bookmark_bar" else ""
                body += [f"    <DT><H3{attr}>{name}</H3>", "    <DL><p>"] + sub + \
                    ["    </DL><p>"]
    return _html_doc(body), count


def chrome_profile(dirs):
    for d in dirs:
        d = os.path.expanduser(d)
        if os.path.isdir(d):
            return d
    return ""


def collect_bookmarks():
    """{表示名: {"kind", "html", "count", "json"}}（パスワードや履歴は入れない）"""
    out = {}
    prof = firefox_profile()
    if prof:
        try:
            html, n = firefox_bookmarks_html(prof)
            if n:
                out["Firefox"] = {"kind": "firefox", "html": html, "count": n}
        except Exception:
            pass
    for label, dirs, _procs in CHROME_LIKE:
        d = chrome_profile(dirs)
        path = os.path.join(d, "Bookmarks") if d else ""
        if not path or not os.path.isfile(path):
            continue
        try:
            with open(path, encoding="utf-8") as f:
                raw = f.read()
            html, n = chrome_bookmarks_html(json.loads(raw))
            if n:
                out[label] = {"kind": "chrome", "html": html, "count": n,
                              "json": raw}
        except Exception:
            pass
    return out


def browser_running(procs):
    for p in procs:
        if subprocess.run(["pgrep", "-x", p], capture_output=True).returncode == 0:
            return True
    return False


def restore_bookmarks(saved, labels):
    """選んだブラウザのブックマークを戻す。[(表示名, 成功, メッセージ)]"""
    home = os.path.expanduser("~")
    results = []
    for label in labels:
        b = saved.get(label)
        if not b:
            continue
        html_path = os.path.join(home, f"ブックマーク_{label.replace(' ', '_')}.html")
        try:
            with open(html_path, "w", encoding="utf-8") as f:
                f.write(b["html"])
        except Exception as e:
            results.append((label, False, f"ファイルを作れませんでした: {e}"))
            continue
        guide = (f"ホームフォルダの「{os.path.basename(html_path)}」を、"
                 f"ブラウザの「ブックマークをインポート」（HTML から）で読み込んでください")
        if b["kind"] == "firefox":
            results.append((label, True,
                            f"{b['count']} 件をファイルにしました。Firefox の"
                            "「ブックマークを管理」→「インポートとバックアップ」→"
                            f"「HTML からインポート」で「{os.path.basename(html_path)}」"
                            "を選んでください"))
            continue
        spec = next((c for c in CHROME_LIKE if c[0] == label), None)
        d = chrome_profile(spec[1]) if spec else ""
        if not d:
            results.append((label, False, f"{label} がまだ使われていません。{guide}"))
            continue
        if browser_running(spec[2]):
            results.append((label, False, f"{label} が開いています。"
                            "ブラウザを閉じてから、もう一度戻してください"))
            continue
        target = os.path.join(d, "Bookmarks")
        try:
            if os.path.exists(target):
                shutil.copy2(target, target + ".yomigaeri-bak")
            with open(target, "w", encoding="utf-8") as f:
                f.write(b["json"])
            results.append((label, True, f"{b['count']} 件を戻しました"))
        except Exception as e:
            results.append((label, False, f"{e}　{guide}"))
    return results


# ------------------------------------------------- もじ窓との連携
MOJI_REPO = "kenjiiida-commits/MojiMado"
JP_INPUT_PKGS = ("ibus-mozc", "fcitx5-mozc", "mozc-utils-gui", "fcitx-mozc",
                 "ibus-anthy", "fcitx5-anthy")


def installed_mado(repo):
    """GitHub の repo から入れた窓シリーズのパッケージ名（入っていなければ ""）。"""
    out = run(["dpkg-query", "-W", "-f=${Package}\t${Homepage}\t${db:Status-Status}\n"])
    key = "/" + repo.split("/")[1].lower()
    for line in out.splitlines():
        cols = line.split("\t")
        if len(cols) == 3 and cols[2] == "installed" and \
                cols[1].lower().rstrip("/").endswith(key):
            return cols[0]
    return ""


def launch_package(pkg):
    """パッケージに入っているアプリを開く。開けたら True。"""
    for line in run(["dpkg", "-L", pkg]).splitlines():
        if line.startswith("/usr/share/applications/") and line.endswith(".desktop"):
            if shutil.which("gio"):
                subprocess.Popen(["gio", "launch", line])
                return True
    exe = shutil.which(pkg)
    if exe:
        subprocess.Popen([exe])
        return True
    return False


def needs_japanese_input(items):
    """日本語入力の設定が要りそうか（日本語入力を使っていた、または GNOME 以外）。"""
    return current_desktop() != "gnome" or any(
        i.get("name") in JP_INPUT_PKGS for i in items)


# ------------------------------------------------- 大事なファイル
# Android アプリの鍵（.jks）のように、なくすと取り返しのつかないファイルを
# 外付け HDD・USB にコピーして、再インストール後に元の場所へ戻す。
IMPORTANT_LABEL = "大事なファイル"
KEY_PATTERNS = (".jks", ".keystore", ".p12", ".pfx")
KEY_NAMES = ("key.properties",)
SCAN_SKIP = {".cache", "node_modules", ".gradle", "build", ".dart_tool",
             ".pub-cache", "snap", ".git", ".venv", "venv", "__pycache__",
             ".var", ".mozilla", ".android", ".local", ".npm", ".cargo",
             ".rustup", ".steam", "Trash", ".thumbnails", "flutter",
             "Sdk", "Android"}   # Android SDK の中の見本の鍵は外す
# 隠しフォルダにあって、探す対象から外れているが大事な鍵
# （Flutter の初期設定では、リリース版もこのデバッグ用の鍵で署名される）
SPECIAL_KEYS = [".android/debug.keystore"]
SENSITIVE_HINT = (".jks", ".keystore", ".p12", ".pfx", "key.properties",
                  ".ssh", ".gnupg", ".pem", ".key")


def important_dirname():
    return f"よみがえり大事なファイル_{platform.node()}"


def important_cfg(cfg=None):
    cfg = cfg if cfg is not None else load_config()
    d = cfg.get("important", {})
    return {"paths": d.get("paths", []), "dest": d.get("dest", ""),
            "auto": d.get("auto", True), "last": d.get("last", ""),
            "encrypt": d.get("encrypt", False)}


def save_important_cfg(imp):
    cfg = load_config()
    cfg["important"] = imp
    save_config(cfg)


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def scan_key_files(limit_sec=30):
    """ホームフォルダから、鍵らしいファイルを探す（ホームからの相対パス）。"""
    home = os.path.expanduser("~")
    found = []
    start = datetime.datetime.now().timestamp()
    for root, dirs, files in os.walk(home):
        dirs[:] = [d for d in dirs if d not in SCAN_SKIP]
        for f in files:
            if f.lower().endswith(KEY_PATTERNS) or f in KEY_NAMES:
                p = os.path.join(root, f)
                if not os.path.islink(p):
                    found.append(os.path.relpath(p, home))
        if datetime.datetime.now().timestamp() - start > limit_sec:
            break
    for rel in SPECIAL_KEYS:
        if os.path.isfile(os.path.join(home, rel)) and rel not in found:
            found.append(rel)
    return sorted(found)


def looks_sensitive(rel):
    r = rel.lower()
    return any(h in r for h in SENSITIVE_HINT)


def _important_files(rel):
    """登録した1つ（ファイルかフォルダ）に含まれるファイル（ホームからの相対）。"""
    home = os.path.expanduser("~")
    src = os.path.join(home, rel)
    if os.path.isfile(src):
        return [rel]
    out = []
    for root, dirs, files in os.walk(src):
        dirs[:] = [d for d in dirs if d not in (".git", "build", ".gradle",
                                               ".dart_tool", "__pycache__")]
        for f in files:
            p = os.path.join(root, f)
            if os.path.isfile(p) and not os.path.islink(p):
                out.append(os.path.relpath(p, home))
    return out


# ---- パスワード（暗号化）
KEYRING_ATTR = ["application", "yomigaeri-mado", "kind", "important-files"]


def keyring_get():
    """Ubuntu のパスワード保管庫（キーリング）から、暗号化のパスワードを取り出す。"""
    if not shutil.which("secret-tool"):
        return ""
    try:
        r = subprocess.run(["secret-tool", "lookup"] + KEYRING_ATTR,
                           capture_output=True, text=True, timeout=10)
        return r.stdout.rstrip("\n") if r.returncode == 0 else ""
    except Exception:
        return ""


def keyring_set(password):
    if not shutil.which("secret-tool"):
        return False
    try:
        r = subprocess.run(["secret-tool", "store", "--label=よみがえり窓 大事なファイル"]
                           + KEYRING_ATTR, input=password, text=True,
                           capture_output=True, timeout=10)
        return r.returncode == 0
    except Exception:
        return False


def keyring_clear():
    if shutil.which("secret-tool"):
        subprocess.run(["secret-tool", "clear"] + KEYRING_ATTR, capture_output=True)


def gpg_run(args, password):
    """gpg をパスワード付きで動かす（パスワードは画面やコマンドに出さない）。"""
    r = subprocess.run(["gpg", "--batch", "--yes", "--quiet", "--pinentry-mode", "loopback",
                        "--passphrase-fd", "0"] + args, input=password + "\n",
                       capture_output=True, text=True, timeout=600)
    if r.returncode != 0:
        msg = r.stderr.strip().splitlines()[-1] if r.stderr.strip() else "gpg エラー"
        if "Bad session key" in r.stderr or "decryption failed" in r.stderr:
            msg = "パスワードが違います"
        raise RuntimeError(msg)


ENC_NAME = "大事なファイル.tar.gpg"


def backup_important(dest, paths=None, password=None):
    """大事なファイルを dest にコピーして、中身が同じかを確かめる。
    暗号化する設定なら、まとめて1つのファイルにしてパスワードで暗号化する。
    (成功したファイル数, 失敗の行, 保存したフォルダ)"""
    imp = important_cfg()
    paths = imp["paths"] if paths is None else paths
    home = os.path.expanduser("~")
    if not paths:
        return 0, [], "大事なファイルが登録されていません"
    if not dest or not os.path.isdir(dest):
        return 0, [f"保存先が見つかりません（外付け HDD・USB を挿していますか？）: {dest}"], ""
    encrypt = imp["encrypt"]
    if encrypt:
        password = password or keyring_get()
        if not password:
            return 0, ["暗号化のパスワードが必要です。「大事なファイル…」から"
                       "「今すぐバックアップ」を押してください"], ""
        if not shutil.which("gpg"):
            return 0, ["gpg が見つかりません（sudo apt install gnupg）"], ""
    root = os.path.join(dest, important_dirname())
    files_root = os.path.join(root, "files")
    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    old_root = os.path.join(root, "old", stamp)
    entries, ok, bad = [], 0, []
    plan = []      # (frel, src, sha)
    for rel in paths:
        if not os.path.exists(os.path.join(home, rel)):
            bad.append(f"見つかりません: ~/{rel}")
            continue
        recs = []
        for frel in _important_files(rel):
            src = os.path.join(home, frel)
            try:
                sha = sha256_of(src)
                plan.append((frel, src, sha))
                recs.append({"path": frel, "sha256": sha, "size": os.path.getsize(src)})
            except Exception as e:
                bad.append(f"~/{frel}: {e}")
        entries.append({"path": rel, "type": "dir" if os.path.isdir(
            os.path.join(home, rel)) else "file", "files": recs})
    os.makedirs(root, exist_ok=True)
    if encrypt:
        enc = os.path.join(root, ENC_NAME)
        # 前回と中身がまったく同じなら作り直さない
        prev = {}
        try:
            with open(os.path.join(root, "manifest.json"), encoding="utf-8") as f:
                pm = json.load(f)
            if pm.get("encrypted"):
                prev = {r["path"]: r["sha256"] for e in pm["entries"] for r in e["files"]}
        except Exception:
            pass
        same = os.path.exists(enc) and prev == {f: h for f, _s, h in plan}
        if not same:
            tmp = tempfile.mkdtemp(prefix="yomigaeri_enc_")
            try:
                tarp = os.path.join(tmp, "files.tar")
                with tarfile.open(tarp, "w") as tar:
                    for frel, src, _sha in plan:
                        tar.add(src, arcname=frel)
                out = enc + ".new"
                gpg_run(["--symmetric", "--cipher-algo", "AES256", "-o", out, tarp], password)
                # 戻せるかを確かめる（復号して中身をくらべる）
                chk = os.path.join(tmp, "check.tar")
                gpg_run(["--decrypt", "-o", chk, out], password)
                if sha256_of(chk) != sha256_of(tarp):
                    raise RuntimeError("暗号化したファイルを確かめられませんでした")
                if os.path.exists(enc):
                    os.makedirs(old_root, exist_ok=True)
                    shutil.move(enc, os.path.join(old_root, ENC_NAME))
                os.replace(out, enc)
                ok = len(plan)
            except Exception as e:
                bad.append(f"暗号化に失敗しました: {e}")
            finally:
                shutil.rmtree(tmp, ignore_errors=True)
        else:
            ok = len(plan)
        # 暗号化に切り替えたら、暗号化していない古いコピーは old に移す
        if ok and os.path.isdir(files_root):
            os.makedirs(old_root, exist_ok=True)
            shutil.move(files_root, os.path.join(old_root, "files（暗号化前）"))
    else:
        for frel, src, sha in plan:
            dst = os.path.join(files_root, frel)
            try:
                if os.path.exists(dst):
                    if sha256_of(dst) == sha:
                        ok += 1
                        continue
                    # 前の版は old/日時/ に残す（上書きで失わないため）
                    keep = os.path.join(old_root, frel)
                    os.makedirs(os.path.dirname(keep), exist_ok=True)
                    shutil.move(dst, keep)
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                shutil.copy2(src, dst)
                if sha256_of(dst) != sha:
                    raise OSError("コピーした中身が元と違います")
                ok += 1
            except Exception as e:
                bad.append(f"~/{frel}: {e}")
    manifest = {"format": 1, "app": f"{APP_NAME} {APP_VERSION}",
                "created": datetime.datetime.now().isoformat(timespec="seconds"),
                "hostname": platform.node(), "home": home, "entries": entries,
                "encrypted": bool(encrypt)}
    tmpm = os.path.join(root, "manifest.json.tmp")
    with open(tmpm, "w", encoding="utf-8") as f:
        json.dump(manifest, f, ensure_ascii=False, indent=2)
    os.replace(tmpm, os.path.join(root, "manifest.json"))
    with open(os.path.join(root, "はじめに読んでください.txt"), "w", encoding="utf-8") as f:
        if encrypt:
            f.write("よみがえり窓でバックアップした大事なファイルです。\n"
                    f"{ENC_NAME} は、パスワードで暗号化してあります（GnuPG・AES256）。\n"
                    "よみがえり窓の「大事なファイル…」→「バックアップから戻す…」で、\n"
                    "パスワードを入れると元の場所に戻せます。\n"
                    "よみがえり窓がなくても、端末で次のように開けます：\n"
                    f"  gpg -d {ENC_NAME} | tar xv\n"
                    "パスワードを忘れると、誰にも開けません。\n")
        else:
            f.write("よみがえり窓でバックアップした大事なファイルです。\n"
                    "files/ の中が、ホームフォルダと同じ並びになっています。\n"
                    "old/ には、上書きする前の古い版が日時ごとに残っています。\n"
                    "鍵ファイル（.jks など）は、なくしたり他人に渡したりしないでください。\n")
    stampj = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
    imp = important_cfg()
    imp["last"] = f"{stampj} {ok} 個" + ("・暗号化" if encrypt else "") + \
        (f"（失敗 {len(bad)}）" if bad else "（確認済み）")
    save_important_cfg(imp)
    return ok, bad, root


def decrypt_important(root, password):
    """暗号化したバックアップを一時フォルダに戻す。(一時フォルダ) 失敗は例外。"""
    tmp = tempfile.mkdtemp(prefix="yomigaeri_dec_")
    try:
        tarp = os.path.join(tmp, "files.tar")
        gpg_run(["--decrypt", "-o", tarp, os.path.join(root, ENC_NAME)], password)
        out = os.path.join(tmp, "files")
        os.makedirs(out)
        with tarfile.open(tarp) as tar:
            try:
                tar.extractall(out, filter="data")
            except TypeError:
                tar.extractall(out)
        os.remove(tarp)
        return tmp
    except Exception:
        shutil.rmtree(tmp, ignore_errors=True)
        raise


def is_encrypted_backup(root):
    try:
        with open(os.path.join(root, "manifest.json"), encoding="utf-8") as f:
            return bool(json.load(f).get("encrypted"))
    except Exception:
        return False


def find_important_backups(extra=()):
    """挿してある外付け HDD・USB などから、大事なファイルのバックアップを探す。"""
    user = os.environ.get("USER") or os.path.basename(os.path.expanduser("~"))
    bases = [f"/media/{user}", "/run/media/" + user, "/mnt", os.path.expanduser("~")]
    bases += [b for b in extra if b]
    found = []
    for b in bases:
        if not os.path.isdir(b):
            continue
        cands = [b]
        try:
            cands += [os.path.join(b, d) for d in os.listdir(b)
                      if os.path.isdir(os.path.join(b, d))]
        except OSError:
            pass
        for c in cands:
            try:
                for d in os.listdir(c):
                    if d.startswith("よみがえり大事なファイル_") and \
                            os.path.isfile(os.path.join(c, d, "manifest.json")):
                        p = os.path.join(c, d)
                        if p not in found:
                            found.append(p)
            except OSError:
                pass
    return found


def important_status(root, files_root=None):
    """バックアップの中身と、今のパソコンの状態をくらべる。
    [(登録したもの, [(ファイル, 状態)])]  状態: same / differ / missing / broken
    暗号化したものは、復号したフォルダを files_root に渡す（ないときは locked）。"""
    with open(os.path.join(root, "manifest.json"), encoding="utf-8") as f:
        man = json.load(f)
    locked = man.get("encrypted") and not files_root
    files_root = files_root or os.path.join(root, "files")
    home = os.path.expanduser("~")
    out = []
    for e in man.get("entries", []):
        files = []
        for r in e.get("files", []):
            b = os.path.join(files_root, r["path"])
            dst = os.path.join(home, r["path"])
            if locked:
                st = "locked"
            elif not os.path.isfile(b) or sha256_of(b) != r["sha256"]:
                st = "broken"
            elif not os.path.exists(dst):
                st = "missing"
            elif sha256_of(dst) == r["sha256"]:
                st = "same"
            else:
                st = "differ"
            files.append((r["path"], st))
        out.append((e["path"], files))
    return man, out


def restore_important(root, rels, files_root=None):
    """選んだものを元の場所へ戻す。今あって中身が違うファイルは .yomigaeri-old に残す。"""
    man, status = important_status(root, files_root)
    files_root = files_root or os.path.join(root, "files")
    home = os.path.expanduser("~")
    done, kept, bad = 0, 0, []
    for rel, files in status:
        if rel not in rels:
            continue
        for frel, st in files:
            src = os.path.join(files_root, frel)
            dst = os.path.join(home, frel)
            if st == "same":
                done += 1
                continue
            if st == "broken":
                bad.append(f"~/{frel}: バックアップが壊れています")
                continue
            try:
                if st == "differ":
                    shutil.copy2(dst, dst + ".yomigaeri-old")
                    kept += 1
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                shutil.copy2(src, dst)
                if sha256_of(dst) != sha256_of(src):
                    raise OSError("戻したファイルの中身が違います")
                done += 1
            except Exception as e:
                bad.append(f"~/{frel}: {e}")
    return done, kept, bad


# ------------------------------------------------------- 書き出し・復元スクリプト
RESTORE_TEMPLATE = r'''#!/bin/bash
# よみがえり窓 復元スクリプト（@CREATED@ 作成）
#
# まっさらな Ubuntu で、このファイルがあるフォルダを開いて
#     bash よみがえり.sh
# と実行すると、よみがえり窓をインストールして、
# 同じフォルダのリスト「@LIST@」を開きます。
# 使い方:  bash よみがえり.sh --help
#（くわしくは「よみがえり.sh の使い方.txt」）

DIR="$(cd "$(dirname "$0")" && pwd)"
LIST="$DIR/@LIST@"

if [ "$1" = "--help" ] || [ "$1" = "-h" ]; then
  cat <<'HELP'
よみがえり.sh の使い方

  このフォルダで端末を開いて（何もない所を右クリック →「端末で開く」）
      bash よみがえり.sh
  と打って Enter。パスワードを聞かれたら Ubuntu のログインパスワードを入れます。
  よみがえり窓が入って開くので、あとは画面の案内に沿って進めます。

  ・インターネットにつながっている必要があります。
  ・フォルダごと使ってください（リストと同じ場所に置いたまま）。
  ・鍵などの大事なファイルは、よみがえり窓の案内の中から戻します。
  くわしくは同じフォルダの「よみがえり.sh の使い方.txt」を見てください。
HELP
  exit 0
fi

echo "=== よみがえり窓 復元スクリプト ==="
echo "リスト: @LIST@"
echo "（使い方の説明は  bash よみがえり.sh --help  で見られます）"
echo

if [ ! -f "$LIST" ]; then
  echo "リストが見つかりません: $LIST"
  exit 1
fi

if ! command -v yomigaeri-mado >/dev/null 2>&1; then
  echo "よみがえり窓をダウンロードしています…"
  TMP="$(mktemp -d)"
  chmod 755 "$TMP"
  DEB="$(python3 - "$TMP" <<'PY'
import json, os, sys, urllib.request
d = sys.argv[1]
req = urllib.request.Request(
    "https://api.github.com/repos/@REPO@/releases/latest",
    headers={"User-Agent": "yomigaeri-mado"})
data = json.load(urllib.request.urlopen(req, timeout=30))
asset = [a for a in data["assets"] if a["name"].endswith(".deb")][0]
path = os.path.join(d, asset["name"])
urllib.request.urlretrieve(asset["browser_download_url"], path)
os.chmod(path, 0o644)
print(path)
PY
)"
  if [ -z "$DEB" ] || [ ! -f "$DEB" ]; then
    echo "ダウンロードに失敗しました。インターネットにつながっているか確認してください。"
    exit 1
  fi
  echo "インストールします（パスワードを聞かれます）"
  sudo apt-get update && sudo apt-get install -y "$DEB" || {
    echo "インストールに失敗しました。"
    exit 1
  }
fi

nohup yomigaeri-mado --restore "$LIST" >/dev/null 2>&1 &
echo "よみがえり窓を開きました。画面の案内に沿って進めてください。"
'''


USAGE_NAME = "よみがえり.sh の使い方.txt"
USAGE_TEXT = """よみがえり.sh の使い方
======================

これは、Ubuntu を入れ直したあとに、アプリや設定を元に戻すためのファイルです。
よみがえり窓がまだ入っていなくても、これ1つで始められます。

■ 用意するもの
  ・このフォルダ（USB メモリや外付け HDD に入ったまま でかまいません）
  ・インターネットにつながったパソコン
  ・Ubuntu のログインパスワード

■ 手順
  1. USB メモリなどをパソコンにさします。
  2. 「ファイル」を開いて、このフォルダ（よみがえり.sh がある所）を開きます。
  3. フォルダの何もない所を右クリックして「端末で開く」を選びます。
     黒い画面（端末）が出てきます。
  4. 次のように打って Enter キーを押します。

         bash よみがえり.sh

     ※ 日本語入力がまだ使えないときは、bash と打ってスペースを1つ入れ、
       よみがえり.sh のファイルを端末の画面へドラッグ＆ドロップします。
       名前が自動で入るので、そのまま Enter キーを押します。
  5. 「パスワード」と出たら、Ubuntu のログインパスワードを打って Enter。
     打っても画面には何も出ませんが、ちゃんと入っています。
  6. よみがえり窓が自動で入って、画面が開きます。
     あとは画面の案内（一本道）に沿って進めるだけです。

■ よみがえり窓がもう入っているとき
  ダウンロードはせず、すぐにこのフォルダのリストを開きます。
  よみがえり窓を起動して「元に戻す」を押しても同じです。

■ うまくいかないとき
  ・「ダウンロードに失敗しました」
      → インターネットにつながっているか確かめて、もう一度実行します。
  ・「リストが見つかりません」
      → よみがえり.sh だけを別の場所にコピーしていませんか。
        フォルダごと使ってください。
  ・「端末で開く」が見つからない
      → 端末（Ctrl + Alt + T）を開いて、cd と打ってスペースを入れ、
        このフォルダを端末へドラッグ＆ドロップして Enter。
        そのあと手順 4 からやります。
  ・使い方を忘れたら、端末で  bash よみがえり.sh --help  と打つと
    この説明の要点が出ます。

■ 大事なファイル（鍵）について
  よみがえり.sh では鍵は戻しません。よみがえり窓が開いたら、
  案内の途中にある「🔑 大事なファイル（鍵など）も戻す…」から戻します。
"""


def write_usage_file(folder):
    """よみがえり.sh の使い方メモをフォルダに置く。"""
    try:
        with open(os.path.join(folder, USAGE_NAME), "w", encoding="utf-8") as f:
            f.write(USAGE_TEXT)
    except Exception:
        pass


def write_restore_script(folder, list_name):
    path = os.path.join(folder, RESTORE_SCRIPT)
    text = (RESTORE_TEMPLATE
            .replace("@LIST@", list_name)
            .replace("@REPO@", HOME_REPO)
            .replace("@CREATED@", datetime.datetime.now()
                     .strftime("%Y-%m-%d %H:%M")))
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    try:
        os.chmod(path, 0o755)
    except Exception:
        pass   # USB メモリ（FAT）などでは実行属性を付けられない
    write_usage_file(folder)
    return path


def write_list_file(path, items, meta):
    data = {"format": LIST_FORMAT, "app": f"{APP_NAME} {APP_VERSION}"}
    data.update(meta)
    data["items"] = items
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
    os.replace(tmp, path)
    write_restore_script(os.path.dirname(os.path.abspath(path)),
                         os.path.basename(path))


def new_meta():
    return {
        "created": datetime.datetime.now().isoformat(timespec="seconds"),
        "hostname": platform.node(),
        "os": os_name(),
        "codename": os_codename(),
        "desktop": current_desktop(),
    }


def auto_list_name():
    return f"よみがえりリスト_{platform.node()}.json"


def cli_export(folder, with_important=True):
    """画面なしの書き出し（自動書き出しから呼ばれる）。"""
    cfg = load_config()
    stamp = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
    try:
        if not os.path.isdir(folder):
            raise RuntimeError(f"保存先が見つかりません（USB を外していませんか？）: {folder}")
        items, _ = collect_items()
        path = os.path.join(folder, auto_list_name())
        archive_previous(folder, auto_list_name(),
                         int(cfg.get("keep_generations", DEFAULT_KEEP)))
        meta = new_meta()
        meta["repos"] = collect_repos()
        write_list_file(path, items, meta)
        cfg = load_config()
        try:
            extra = export_extras(path)
        except Exception as e:
            extra = f"設定・データは失敗: {e}"
        imp = important_cfg()
        if with_important and imp["auto"] and imp["paths"] and imp["dest"]:
            ok, bad, _r = backup_important(imp["dest"])
            extra += f" / 大事なファイル {ok} 個" + (f"（失敗 {len(bad)}）" if bad else "")
            if bad:
                notify("よみがえり窓：大事なファイルをバックアップできませんでした",
                       bad[0] + "　外付け HDD・USB を挿して、「大事なファイル…」から"
                       "「今すぐバックアップ」を押してください。")
        cfg = load_config()
        cfg["last_export"] = f"{stamp} 成功（{len(items)} 個 / {extra}）"
        cfg["last_success"] = datetime.datetime.now().isoformat(timespec="seconds")
        save_config(cfg)
        print(f"書き出しました: {path}")
        return 0
    except Exception as e:
        cfg["last_export"] = f"{stamp} 失敗: {e}"
        save_config(cfg)
        print(f"書き出しに失敗しました: {e}", file=sys.stderr)
        days = stale_days(cfg)
        limit = int(cfg.get("notify_days", DEFAULT_NOTIFY_DAYS))
        if days is None or days >= limit:
            notify("よみがえり窓：リストを書き出せていません",
                   (f"{days} 日間、" if days else "") +
                   "自動書き出しに失敗しています。保存先の USB を挿すか、"
                   "よみがえり窓の「自動書き出し…」で保存先を確かめてください。")
        return 1


def find_lists():
    """保存したリスト（よみがえりリスト_….json）を、保存先・USB などから探す。新しい順。"""
    cfg = load_config()
    user = os.environ.get("USER") or os.path.basename(os.path.expanduser("~"))
    places = save_dests(cfg) + [cfg.get("auto_export", {}).get("folder", ""),
                                important_cfg(cfg)["dest"],
              os.path.expanduser("~/ダウンロード"), os.path.expanduser("~/Downloads"),
              os.path.expanduser("~")]
    for base in (f"/media/{user}", f"/run/media/{user}"):
        if os.path.isdir(base):
            for d in os.listdir(base):
                p = os.path.join(base, d)
                places.append(p)
                try:
                    places += [os.path.join(p, x) for x in os.listdir(p)
                               if os.path.isdir(os.path.join(p, x))]
                except OSError:
                    pass
    found = {}
    for pl in places:
        if not pl or not os.path.isdir(pl):
            continue
        try:
            names = os.listdir(pl)
        except OSError:
            continue
        for sub in [n for n in names if n.startswith("よみがえりセット_")
                    and os.path.isdir(os.path.join(pl, n))]:
            try:
                names = names + [os.path.join(sub, x) for x in
                                 os.listdir(os.path.join(pl, sub))]
            except OSError:
                pass
        for n in names:
            if os.path.basename(n).startswith(("よみがえりリスト", "よみがえりセット")) \
                    and n.endswith(".json") and \
                    "_設定" not in n:
                p = os.path.realpath(os.path.join(pl, n))
                found[p] = os.path.getmtime(p)
    return sorted(found, key=lambda p: -found[p])


def human_ago(iso):
    try:
        t = datetime.datetime.fromisoformat(iso)
    except Exception:
        return ""
    d = datetime.datetime.now() - t
    if d.days >= 1:
        return f"{d.days} 日前"
    if d.seconds >= 3600:
        return f"{d.seconds // 3600} 時間前"
    return "さっき"


# ------------------------------------------------- 保存先（2か所以上）
def save_dests(cfg=None):
    """保存先の一覧。前の版の「自動書き出しの保存先」も引きつぐ。"""
    cfg = cfg if cfg is not None else load_config()
    dests = cfg.get("save_dests")
    if dests is None:
        dests = [d for d in (cfg.get("auto_export", {}).get("folder", ""),
                             important_cfg(cfg)["dest"]) if d]
        dests = list(dict.fromkeys(dests))
    return dests


def set_save_dests(dests):
    cfg = load_config()
    cfg["save_dests"] = list(dict.fromkeys(d for d in dests if d))
    save_config(cfg)


def save_all(dests=None, password=None, with_important=True):
    """つながっている保存先すべてに保存する。[(保存先, 成功, [説明の行])]"""
    dests = save_dests() if dests is None else dests
    results = []
    imp = important_cfg()
    for d in dests:
        if not os.path.isdir(d):
            results.append((d, False, ["見つかりません（USB や外付け HDD を挿してください）"]))
            continue
        lines = []
        rc = cli_export(d, with_important=False)
        lines.append(("✓ " if rc == 0 else "✗ ") + load_config().get("last_export", ""))
        ok_all = rc == 0
        if with_important and imp["paths"]:
            ok, bad, _root = backup_important(d, password=password)
            if bad:
                ok_all = False
                lines.append("✗ 大事なファイル：" + "　".join(bad))
            else:
                lines.append(f"✓ 大事なファイル {ok} 個" +
                             ("（暗号化して確かめました）" if imp["encrypt"]
                              else "（中身が元と同じことを確かめました）"))
        cfg = load_config()
        if ok_all:
            cfg.setdefault("dest_last", {})[d] = datetime.datetime.now().isoformat(
                timespec="seconds")
            save_config(cfg)
        results.append((d, ok_all, lines))
    return results


def cli_export_all():
    """自動保存（タイマー）から呼ばれる。つながっている保存先すべてに保存する。"""
    res = save_all()
    good = [d for d, ok, _l in res if ok]
    for d, ok, lines in res:
        print(("成功" if ok else "失敗"), d, " / ".join(lines))
    if not good:
        cfg = load_config()
        days = stale_days(cfg)
        limit = int(cfg.get("notify_days", DEFAULT_NOTIFY_DAYS))
        if days is None or days >= limit:
            notify("よみがえり窓：保存できていません",
                   (f"{days} 日間、" if days else "") +
                   "保存先がつながっていません。USB や外付け HDD を挿してください。")
        return 1
    bad = [l for _d, ok, lines in res for l in lines if l.startswith("✗")]
    if bad:
        notify("よみがえり窓：保存の一部に失敗しました", bad[0])
    return 0


# ------------------------------------------------- 保存の健康診断
def check_backup(dest, password=None):
    """1つの保存先を診断する。[(印, 文)]  印は ok / warn / ng"""
    out = []
    if not os.path.isdir(dest):
        return [("warn", "つながっていません（USB や外付け HDD を挿すと診断できます）")]
    lp = os.path.join(dest, auto_list_name())
    if not os.path.exists(lp):
        out.append(("ng", "アプリの一覧が保存されていません"))
    else:
        try:
            with open(lp, encoding="utf-8") as f:
                data = json.load(f)
            age = (datetime.datetime.now() - datetime.datetime.fromtimestamp(
                os.path.getmtime(lp))).days
            out.append(("ok" if age < 30 else "warn",
                        f"アプリの一覧：{len(data.get('items', []))} 個（{age} 日前に保存）"
                        + ("　※古くなっています。保存しなおしましょう" if age >= 30 else "")))
        except Exception as e:
            out.append(("ng", f"アプリの一覧が読めません（壊れています）: {e}"))
        sp, dp = companion_paths(lp)
        if os.path.exists(sp):
            try:
                with open(sp, encoding="utf-8") as f:
                    info = json.load(f)
                out.append(("ok", f"デスクトップの設定：{len(info.get('desktop', {}))} 種類"
                            f"・ブックマーク：{len(info.get('bookmarks', {}))} ブラウザ"))
                if info.get("data"):
                    try:
                        with tarfile.open(dp, "r:gz") as tar:
                            n = len(tar.getmembers())
                        out.append(("ok", f"個人データ：{n} 個のファイルを読めました"))
                    except Exception as e:
                        out.append(("ng", f"個人データが読めません（壊れています）: {e}"))
            except Exception as e:
                out.append(("ng", f"設定のファイルが読めません: {e}"))
        if os.path.exists(os.path.join(dest, RESTORE_SCRIPT)):
            out.append(("ok", f"復元スクリプト（{RESTORE_SCRIPT}）があります"))
        else:
            out.append(("warn", f"復元スクリプト（{RESTORE_SCRIPT}）がありません"))
    root = os.path.join(dest, important_dirname())
    if important_cfg()["paths"] or os.path.isdir(root):
        if not os.path.isfile(os.path.join(root, "manifest.json")):
            out.append(("ng", "大事なファイルが保存されていません"))
        else:
            tmp = None
            try:
                files_root = None
                skip = False
                if is_encrypted_backup(root):
                    password = password or keyring_get()
                    if not password:
                        out.append(("warn", "大事なファイル：暗号化されています"
                                    "（パスワードがないので、中身までは確かめていません）"))
                        skip = True
                    else:
                        tmp = decrypt_important(root, password)
                        files_root = os.path.join(tmp, "files")
                if not skip:
                    _man, st = important_status(root, files_root)
                    files = [x for _r, fl in st for x in fl]
                    broken = [f for f, s_ in files if s_ == "broken"]
                    if broken:
                        out.append(("ng", f"大事なファイル：{len(broken)} 個が壊れています：" +
                                    "、".join(broken[:5])))
                    else:
                        out.append(("ok", f"大事なファイル：{len(files)} 個とも中身を確かめました" +
                                    ("（暗号化・パスワードで開けました）" if files_root else "")))
            except Exception as e:
                out.append(("ng", f"大事なファイルを確かめられません：{e}"))
            finally:
                if tmp:
                    shutil.rmtree(tmp, ignore_errors=True)
    try:
        free = shutil.disk_usage(dest).free
        out.append(("ok" if free > 1024 ** 3 else "warn",
                    f"空き容量：{human_size(free)}" +
                    ("　※少なくなっています" if free <= 1024 ** 3 else "")))
    except Exception:
        pass
    return out


# ------------------------------------------------- もう1台を同じ環境に
def make_set(parent, name, desktop=True, repos=True):
    """個人データを除いた「セット」を作る。（セットのフォルダ, リストのパス, 個数）"""
    safe = re.sub(r'[\\/:*?"<>|]', "_", name.strip()) or "セット"
    folder = os.path.join(parent, f"よみがえりセット_{safe}")
    os.makedirs(folder, exist_ok=True)
    path = os.path.join(folder, f"よみがえりセット_{safe}.json")
    items, _f = collect_items()
    meta = new_meta()
    meta["set_name"] = name
    meta["repos"] = collect_repos() if repos else []
    write_list_file(path, items, meta)
    sp, dp = companion_paths(path)
    if desktop:
        export_extras(path, with_data=False)
    else:
        for x in (sp, dp):
            if os.path.exists(x):
                os.remove(x)
    with open(os.path.join(folder, "はじめに読んでください.txt"), "w", encoding="utf-8") as f:
        f.write(f"よみがえり窓で作った「{name}」のセットです。\n"
                "アプリの一覧" + ("・デスクトップの設定" if desktop else "") +
                ("・追加の入手先" if repos else "") + "が入っています。\n"
                "個人データ・ブックマーク・大事なファイル（鍵）は入っていません。\n\n"
                "そろえたいパソコンで、このフォルダを開いて\n"
                f"    bash {RESTORE_SCRIPT}\n"
                "と実行すると、よみがえり窓が入って、このセットが開きます。\n"
                f"くわしい手順は「{USAGE_NAME}」を見てください。\n")
    return folder, path, len(items)


# ------------------------------------------------------------ 自動書き出し
def launcher_command():
    """systemd から自分を起動するためのコマンド。"""
    exe = shutil.which("yomigaeri-mado")
    if exe and os.path.realpath(exe).startswith("/usr/"):
        return [exe]
    return [sys.executable, os.path.abspath(__file__)]


def systemd_quote(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') \
        .replace("%", "%%") + '"'


def set_auto_export(enabled, folder="", period="weekly"):
    """systemd のユーザータイマーを作る／止める。(成功, メッセージ)"""
    if shutil.which("systemctl") is None:
        return False, "systemctl が見つかりません。"
    service = os.path.join(SYSTEMD_DIR, UNIT + ".service")
    timer = os.path.join(SYSTEMD_DIR, UNIT + ".timer")
    if not enabled:
        subprocess.run(["systemctl", "--user", "disable", "--now",
                        UNIT + ".timer"], capture_output=True)
        for p in (service, timer):
            if os.path.exists(p):
                os.remove(p)
        subprocess.run(["systemctl", "--user", "daemon-reload"],
                       capture_output=True)
        return True, "自動書き出しを止めました。"
    os.makedirs(SYSTEMD_DIR, exist_ok=True)
    cmd = " ".join(systemd_quote(c) for c in launcher_command())
    with open(service, "w", encoding="utf-8") as f:
        f.write("[Unit]\n"
                "Description=Yomigaeri-mado automatic list export\n\n"
                "[Service]\n"
                "Type=oneshot\n"
                f"ExecStart={cmd} --export-all\n")
    with open(timer, "w", encoding="utf-8") as f:
        f.write("[Unit]\n"
                "Description=Yomigaeri-mado automatic list export\n\n"
                "[Timer]\n"
                f"OnCalendar={'daily' if period == 'daily' else 'weekly'}\n"
                "Persistent=true\n"
                "RandomizedDelaySec=10min\n\n"
                "[Install]\n"
                "WantedBy=timers.target\n")
    subprocess.run(["systemctl", "--user", "daemon-reload"],
                   capture_output=True)
    r = subprocess.run(["systemctl", "--user", "enable", "--now",
                        UNIT + ".timer"], capture_output=True, text=True)
    if r.returncode != 0:
        return False, "タイマーを登録できませんでした。\n" + r.stderr
    return True, "自動書き出しを設定しました。"


def next_auto_export():
    out = run(["systemctl", "--user", "show", UNIT + ".timer",
               "-p", "NextElapseUSecRealtime", "--value"]).strip()
    return out if out and out != "n/a" else ""


# ------------------------------------------------- インストール後の設定（ユーザー）
def mozc_input():
    """GNOME の入力ソースに Mozc を追加する（すでにあれば何もしない）。"""
    if current_desktop() != "gnome":
        return False, ("GNOME 以外のデスクトップでは自動で設定できません。"
                       "仕上げの「日本語入力を設定する（もじ窓）」を使ってください")
    key = ["org.gnome.desktop.input-sources", "sources"]
    cur = run(["gsettings", "get"] + key).strip()
    if not cur:
        return False, "gsettings が使えません"
    if cur.startswith("@a(ss)"):
        cur = cur[len("@a(ss)"):].strip()
    try:
        sources = list(ast.literal_eval(cur))
    except Exception:
        return False, f"入力ソースを読み取れません: {cur}"
    if ("ibus", "mozc-jp") in sources:
        return True, "すでに追加されています"
    sources.append(("ibus", "mozc-jp"))
    val = "[" + ", ".join(f"('{a}', '{b}')" for a, b in sources) + "]"
    r = subprocess.run(["gsettings", "set"] + key + [val],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return False, r.stderr.strip()
    return True, "追加しました（反映されないときはログインし直してください）"


USER_ACTIONS = {"mozc_input": mozc_input}


# ------------------------------------------------------- インストール用の台本
GITHUB_FETCHER = r'''
import json, subprocess, sys, urllib.request, os
repo, dest = sys.argv[1], sys.argv[2]
def log(*a): print(*a, file=sys.stderr, flush=True)
req = urllib.request.Request(
    "https://api.github.com/repos/%s/releases/latest" % repo,
    headers={"Accept": "application/vnd.github+json",
             "User-Agent": "yomigaeri-mado"})
try:
    data = json.load(urllib.request.urlopen(req, timeout=30))
except Exception as e:
    log("GitHub に接続できませんでした:", repo, e); sys.exit(1)
debs = [a for a in data.get("assets", []) if a["name"].endswith(".deb")]
if not debs:
    log("最新リリースに DEB ファイルがありません:", repo); sys.exit(1)
arch = subprocess.run(["dpkg", "--print-architecture"],
                      capture_output=True, text=True).stdout.strip()
def score(a):
    n = a["name"]
    return (arch in n) * 2 + ("_all" in n or "-all" in n)
asset = max(debs, key=score)
path = os.path.join(dest, os.path.basename(asset["name"]))
log("ダウンロード:", data.get("tag_name", "?"), asset["name"])
try:
    with urllib.request.urlopen(asset["browser_download_url"], timeout=300) as r, \
            open(path, "wb") as f:
        while True:
            b = r.read(1 << 20)
            if not b:
                break
            f.write(b)
except Exception as e:
    log("ダウンロードに失敗しました:", e); sys.exit(1)
os.chmod(path, 0o644)
print(path)
'''


def build_install_script(items, fetcher_path="", work_dir="", repos=None):
    """root で1回だけ実行する bash 台本を作る。
    進み具合は ##START / ##OK / ##NG の行で知らせる。"""
    q = shlex.quote
    lines = [
        "#!/bin/bash",
        "export DEBIAN_FRONTEND=noninteractive",
        "say(){ echo \"$@\"; }",
    ]

    def step(kind, name, install_cmd):
        key = (kind, name)
        n = q(name)
        pre = PRE_ROOT.get(key, [])
        post = POST_ROOT.get(key, [])
        body = "; ".join(pre + [""]) if pre else ""
        ok = f"say '##OK {kind}' {n}"
        if post:
            ok = "; ".join(post + [ok])
        return [
            f"say '##START {kind}' {n}",
            f"{body}if {install_cmd}; then {ok}; else say '##NG {kind}' {n}; fi",
        ]

    apts = [i for i in items if i["kind"] == "apt"]
    ghs = [i for i in items if i["kind"] == "github"]
    snaps = [i for i in items if i["kind"] == "snap"]
    flats = [i for i in items if i["kind"] == "flatpak"]

    if apts and repos:
        lines.append("say '##INFO 追加の入手先を登録しています…'")
        for r in repos:
            for kp, b64 in r.get("keys", {}).items():
                lines += [f"if [ ! -e {q(kp)} ]; then mkdir -p {q(os.path.dirname(kp))};"
                          f" echo {q(b64)} | base64 -d > {q(kp)};"
                          f" chmod 644 {q(kp)}; fi"]
            if r.get("file"):
                dest = os.path.join(SOURCES_DIR, os.path.basename(r["file"]))
                lines += [f"if [ ! -e {q(dest)} ]; then"
                          f" echo {q(base64.b64encode(r['content'].encode()).decode())}"
                          f" | base64 -d > {q(dest)}; chmod 644 {q(dest)};"
                          f" say '##INFO 入手先を登録しました: ' {q(r['file'])}; fi"]
    if apts or ghs:
        lines += ["say '##INFO apt の一覧を更新しています…'", "apt-get update"]
    for i in apts:
        lines += step("apt", i["name"], f"apt-get install -y {q(i['name'])}")
    for i in ghs:
        lines += step("github", i["name"],
                      f"f=$(python3 {q(fetcher_path)} {q(i['repo'])} "
                      f"{q(work_dir)}) && apt-get install -y \"$f\"")
    for i in snaps:
        opts = ""
        if i.get("channel"):
            opts += " --channel=" + q(i["channel"])
        if i.get("classic"):
            opts += " --classic"
        lines += step("snap", i["name"], f"snap install {q(i['name'])}{opts}")
    if flats:
        lines += [
            "if ! command -v flatpak >/dev/null; then",
            "  say '##INFO Flatpak 本体を入れています…'",
            "  apt-get update && apt-get install -y flatpak",
            "fi",
            "flatpak remote-add --if-not-exists flathub "
            "https://dl.flathub.org/repo/flathub.flatpakrepo",
        ]
    for i in flats:
        origin = q(i.get("origin") or "flathub")
        lines += step("flatpak", i["name"],
                      f"flatpak install -y --noninteractive {origin} "
                      f"{q(i['name'])}")
    lines.append("say '##DONE'")
    return "\n".join(lines) + "\n"


# ====================================================================== 画面
def run_gui(open_path=None, wizard=False):
    from PySide6.QtCore import QProcess, Qt, QTimer
    from PySide6.QtGui import QAction, QColor, QFont
    from PySide6.QtWidgets import (
        QApplication, QCheckBox, QComboBox, QDialog, QDialogButtonBox,
        QAbstractItemView, QFileDialog, QFormLayout, QHBoxLayout, QHeaderView, QInputDialog,
        QLabel, QLineEdit, QListWidget, QListWidgetItem, QMainWindow, QScrollArea, QStackedWidget,
        QSpinBox, QTextBrowser, QMessageBox, QPlainTextEdit,
        QProgressBar, QPushButton, QSplitter, QTableWidget, QTableWidgetItem,
        QToolBar, QVBoxLayout, QWidget,
    )

    COL_CHECK, COL_KIND, COL_NAME, COL_DESC, COL_STATE = range(5)
    SET_HINT = "セットで選ぶ…"

    class AutoExportDialog(QDialog):
        def __init__(self, parent):
            super().__init__(parent)
            self.setWindowTitle("自動書き出しの設定")
            cfg = load_config().get("auto_export", {})
            form = QFormLayout(self)
            self.enable = QCheckBox("リストを自動で書き出す")
            self.enable.setChecked(cfg.get("enabled", False))
            form.addRow(self.enable)
            row = QHBoxLayout()
            self.folder = QLineEdit(cfg.get("folder", ""))
            self.folder.setPlaceholderText("クラウドや USB のフォルダがおすすめ")
            b = QPushButton("選ぶ…")
            b.clicked.connect(self.pick)
            row.addWidget(self.folder, 1)
            row.addWidget(b)
            form.addRow("保存先", row)
            self.period = QComboBox()
            self.period.addItem("毎週", "weekly")
            self.period.addItem("毎日", "daily")
            self.period.setCurrentIndex(
                1 if cfg.get("period") == "daily" else 0)
            form.addRow("間隔", self.period)
            allcfg = load_config()
            self.keep = QSpinBox()
            self.keep.setRange(0, 50)
            self.keep.setValue(int(allcfg.get("keep_generations", DEFAULT_KEEP)))
            self.keep.setSuffix(" 回分")
            self.keep.setToolTip("上書きする前の書き出しを「過去の書き出し」フォルダに残します。"
                                 "0 にすると残しません。")
            form.addRow("過去の書き出しを残す", self.keep)
            self.ndays = QSpinBox()
            self.ndays.setRange(1, 90)
            self.ndays.setValue(int(allcfg.get("notify_days", DEFAULT_NOTIFY_DAYS)))
            self.ndays.setSuffix(" 日")
            form.addRow("書き出せていないとき通知するまで", self.ndays)
            last = load_config().get("last_export", "まだありません")
            nxt = next_auto_export() if cfg.get("enabled") else ""
            info = QLabel(f"前回: {last}" + (f"\n次回: {nxt}" if nxt else ""))
            info.setWordWrap(True)
            form.addRow(info)
            note = QLabel(
                "保存先には「" + auto_list_name() + "」と復元スクリプト"
                f"「{RESTORE_SCRIPT}」、デスクトップ設定と個人データが上書き保存されます。\n"
                "パソコンが切れていた日は、次に起動したときに書き出します。")
            note.setWordWrap(True)
            form.addRow(note)
            btns = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
            btns.accepted.connect(self.accept)
            btns.rejected.connect(self.reject)
            form.addRow(btns)
            self.resize(520, 0)

        def pick(self):
            d = QFileDialog.getExistingDirectory(
                self, "保存先フォルダ", self.folder.text() or
                os.path.expanduser("~"))
            if d:
                self.folder.setText(d)

        def accept(self):
            on = self.enable.isChecked()
            folder = self.folder.text().strip()
            if on and not os.path.isdir(folder):
                QMessageBox.warning(self, APP_NAME, "保存先のフォルダを選んでください。")
                return
            ok, msg = set_auto_export(on, folder, self.period.currentData())
            if not ok:
                QMessageBox.critical(self, APP_NAME, msg)
                return
            cfg = load_config()
            cfg["auto_export"] = {"enabled": on, "folder": folder,
                                  "period": self.period.currentData()}
            cfg["keep_generations"] = self.keep.value()
            cfg["notify_days"] = self.ndays.value()
            save_config(cfg)
            if on:
                rc = cli_export(folder)
                msg += ("\n今すぐ1回書き出しました。" if rc == 0 else
                        "\n試しの書き出しに失敗しました: " +
                        load_config().get("last_export", ""))
            QMessageBox.information(self, APP_NAME, msg)
            super().accept()

    class DataChoiceDialog(QDialog):
        """バックアップする個人データを選ぶ。"""
        def __init__(self, parent):
            super().__init__(parent)
            self.setWindowTitle("バックアップする個人データ")
            self.cfg = load_config()
            choice = self.cfg.get("data_choice", {})
            home = os.path.expanduser("~")
            v = QVBoxLayout(self)
            v.addWidget(QLabel("書き出しのとき、リストと一緒に保存するものを選んでください。\n"
                               "（パスワードや鍵などの大事な情報は入れません）"))
            self.boxes = {}
            for label, rels, default in DATA_CANDIDATES:
                ex = [r for r in rels if os.path.exists(os.path.join(home, r))]
                need = DATA_REQUIRES.get(label)
                if need and not os.path.exists(os.path.join(home, need)):
                    ex = []
                size = sum(path_size(os.path.join(home, r)) for r in ex)
                cb = QCheckBox(f"{label}　（{human_size(size)}）" if ex
                               else f"{label}　（見つかりません）")
                cb.setChecked(bool(ex) and choice.get(label, default))
                cb.setEnabled(bool(ex))
                cb.setToolTip("、".join("~/" + r for r in rels))
                self.boxes[label] = cb
                v.addWidget(cb)
            v.addWidget(QLabel("壁紙の画像は、ホームフォルダ内にあれば自動で保存します。"))
            found = [l for l, dirs, _p in CHROME_LIKE
                     if (lambda d: d and os.path.isfile(os.path.join(d, "Bookmarks")))(
                         chrome_profile(dirs))]
            if firefox_profile():
                found.insert(0, "Firefox")
            self.bm_box = QCheckBox(
                f"{BOOKMARK_LABEL}　（{('・'.join(found)) if found else '見つかりません'}）"
                "　※パスワードや履歴は入れません")
            self.bm_box.setChecked(bool(found) and choice.get(BOOKMARK_LABEL, True))
            self.bm_box.setEnabled(bool(found))
            v.addWidget(self.bm_box)
            v.addWidget(QLabel("<b>アプリのデータ（Snap・Flatpak）</b>"
                               "　※ブラウザはパスワードが入っているので出てきません"))
            chosen = set(self.cfg.get("app_data", []))
            self.app_boxes = {}
            sc = QScrollArea()
            sc.setWidgetResizable(True)
            sc.setMaximumHeight(170)
            inner = QWidget()
            iv = QVBoxLayout(inner)
            cands = app_data_candidates()
            if not cands:
                iv.addWidget(QLabel("データのあるアプリは見つかりませんでした。"))
            for key, label, rels, size in cands:
                name = key.split(":", 1)[1]
                text = f"{label}　（{human_size(size)}）"
                if name in APPDATA_CAUTION:
                    text += "　⚠ ログイン情報も含まれます。保存先の管理に注意"
                cb = QCheckBox(text)
                cb.setChecked(key in chosen)
                cb.setToolTip("、".join("~/" + r for r in rels))
                self.app_boxes[key] = cb
                iv.addWidget(cb)
            iv.addStretch(1)
            sc.setWidget(inner)
            v.addWidget(sc)
            v.addWidget(QLabel("ほかに保存したいフォルダ・ファイル（ホームフォルダの中）:"))
            self.extra = QListWidget()
            for rel in self.cfg.get("data_extra", []):
                self.extra.addItem(rel)
            v.addWidget(self.extra)
            row = QHBoxLayout()
            b_add = QPushButton("フォルダを追加…")
            b_add.clicked.connect(self.add_folder)
            b_addf = QPushButton("ファイルを追加…")
            b_addf.clicked.connect(self.add_file)
            b_del = QPushButton("選んだものを外す")
            b_del.clicked.connect(
                lambda: [self.extra.takeItem(self.extra.row(i))
                         for i in self.extra.selectedItems()])
            for b in (b_add, b_addf, b_del):
                row.addWidget(b)
            v.addLayout(row)
            btns = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
            btns.accepted.connect(self.accept)
            btns.rejected.connect(self.reject)
            v.addWidget(btns)
            self.resize(620, 680)

        def _add(self, path):
            home = os.path.expanduser("~")
            if not path:
                return
            path = os.path.abspath(path)
            if not path.startswith(home + "/"):
                QMessageBox.warning(self, APP_NAME, "ホームフォルダの中から選んでください。")
                return
            rel = os.path.relpath(path, home)
            if data_forbidden(rel):
                QMessageBox.warning(self, APP_NAME,
                                    "パスワードや鍵が入っている場所なので、保存できません。")
                return
            size = path_size(path)
            if size > 500 * 1024 * 1024:
                ans = QMessageBox.question(
                    self, APP_NAME, f"{human_size(size)} あります。大きいですが追加しますか？")
                if ans != QMessageBox.Yes:
                    return
            if not self.extra.findItems(rel, Qt.MatchExactly):
                self.extra.addItem(rel)

        def add_folder(self):
            self._add(QFileDialog.getExistingDirectory(
                self, "保存するフォルダ", os.path.expanduser("~")))

        def add_file(self):
            self._add(QFileDialog.getOpenFileName(
                self, "保存するファイル", os.path.expanduser("~"))[0])

        def accept(self):
            cfg = load_config()
            cfg["data_choice"] = {l: cb.isChecked() for l, cb in self.boxes.items()
                                  if cb.isEnabled()}
            if self.bm_box.isEnabled():
                cfg["data_choice"][BOOKMARK_LABEL] = self.bm_box.isChecked()
            cfg["data_extra"] = [self.extra.item(i).text()
                                 for i in range(self.extra.count())]
            cfg["app_data"] = [k for k, cb in self.app_boxes.items()
                               if cb.isChecked()]
            save_config(cfg)
            super().accept()

    class RestorePicker(QWidget):
        """デスクトップ設定と個人データのチェック一覧（ダイアログとかんたん復元で共用）。"""
        def __init__(self, settings_path, data_path):
            super().__init__()
            with open(settings_path, encoding="utf-8") as f:
                self.info = json.load(f)
            self.data_path = data_path
            outer = QVBoxLayout(self)
            outer.setContentsMargins(0, 0, 0, 0)
            sc = QScrollArea()
            sc.setWidgetResizable(True)
            inner = QWidget()
            v = QVBoxLayout(inner)
            v.addWidget(QLabel(f"{self.info.get('created', '?')} に保存したものです。"
                               "戻したいものにチェックを入れてください。"))
            self.desk = {}
            if self.info.get("desktop"):
                v.addWidget(QLabel("<b>デスクトップの設定</b>"))
                for label in self.info["desktop"]:
                    fits = group_fits(label)
                    cb = QCheckBox(label + ("" if fits else
                                            "　（今のデスクトップでは使われません）"))
                    cb.setChecked(fits)
                    self.desk[label] = cb
                    v.addWidget(cb)
            self.data = {}
            if self.info.get("data") and os.path.exists(data_path):
                v.addWidget(QLabel("<b>個人データ</b>（同じ名前のファイルは上書きします）"))
                for e in self.info["data"]:
                    cb = QCheckBox(e["label"])
                    cb.setToolTip("、".join("~/" + p for p in e["paths"]))
                    cb.setChecked(True)
                    self.data[e["label"]] = cb
                    v.addWidget(cb)
            elif self.info.get("data"):
                v.addWidget(QLabel("個人データのファイルが見つかりません: " +
                                   os.path.basename(data_path)))
            self.bm = {}
            if self.info.get("bookmarks"):
                v.addWidget(QLabel("<b>ブラウザのブックマーク</b>"
                                   "（Chrome 系はブラウザを閉じてから戻してください）"))
                for label, b in self.info["bookmarks"].items():
                    cb = QCheckBox(f"{label}　（{b.get('count', 0)} 件）")
                    cb.setChecked(True)
                    self.bm[label] = cb
                    v.addWidget(cb)
            v.addStretch(1)
            sc.setWidget(inner)
            outer.addWidget(sc)

        def anything(self):
            return any(cb.isChecked() for cb in
                       list(self.desk.values()) + list(self.data.values()) +
                       list(self.bm.values()))

        def apply(self):
            """選んだものを戻して、結果の行を返す。"""
            labels_d = [l for l, cb in self.data.items() if cb.isChecked()]
            labels_s = [l for l, cb in self.desk.items() if cb.isChecked()]
            lines = []
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                # 画像などのデータを先に戻す（壁紙の設定が画像を指すため）
                if labels_d:
                    try:
                        restore_data.skipped = []
                        n = restore_data(self.data_path, labels_d,
                                         self.info["data"])
                        lines.append(f"✓ 個人データ {len(labels_d)} 種類（{n} 個）")
                        for sk in getattr(restore_data, "skipped", []):
                            lines.append(f"✗ {sk}：アプリを一度起動してから、"
                                         "もう一度「設定とデータを戻す」をしてください")
                    except Exception as e:
                        lines.append(f"✗ 個人データ: {e}")
                for label, ok, msg in restore_desktop(
                        self.info.get("desktop", {}), labels_s,
                        self.info.get("home", "")):
                    lines.append(("✓ " if ok else "✗ ") + label +
                                 ("" if ok else f": {msg}"))
                labels_b = [l for l, cb in self.bm.items() if cb.isChecked()]
                for label, ok, msg in restore_bookmarks(
                        self.info.get("bookmarks", {}), labels_b):
                    lines.append(("✓ " if ok else "✗ ") +
                                 f"ブックマーク（{label}）：{msg}")
            finally:
                QApplication.restoreOverrideCursor()
            return lines

    class RestoreDialog(QDialog):
        """デスクトップ設定と個人データを戻す。"""
        def __init__(self, parent, settings_path, data_path):
            super().__init__(parent)
            self.setWindowTitle("設定とデータを戻す")
            v = QVBoxLayout(self)
            v.addWidget(QLabel("アプリをインストールした後に戻すのがおすすめです。"))
            self.picker = RestorePicker(settings_path, data_path)
            v.addWidget(self.picker, 1)
            btns = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
            btns.button(QDialogButtonBox.Ok).setText("戻す")
            btns.accepted.connect(self.accept)
            btns.rejected.connect(self.reject)
            v.addWidget(btns)
            self.resize(480, 520)

        def accept(self):
            if not self.picker.anything():
                super().reject()
                return
            lines = self.picker.apply()
            QMessageBox.information(
                self, APP_NAME, "戻しました。\n" + "\n".join(lines) +
                "\n\n全部を反映させるには、一度ログアウトしてログインし直してください。")
            super().accept()

    def html_dialog(parent, title, html):
        d = QDialog(parent)
        d.setWindowTitle(title)
        v = QVBoxLayout(d)
        t = QTextBrowser()
        t.setHtml(html)
        v.addWidget(t)
        bb = QDialogButtonBox(QDialogButtonBox.Close)
        bb.rejected.connect(d.reject)
        v.addWidget(bb)
        d.resize(640, 560)
        d.exec()

    class RestoreWizard(QDialog):
        """かんたん復元：アプリ → 設定とデータ → 仕上げ を順に進める。"""
        def __init__(self, win):
            super().__init__(win)
            self.win = win
            self.setWindowTitle("かんたん復元")
            self.setWindowFlag(Qt.WindowStaysOnTopHint, True)
            self.resize(560, 560)
            meta = win.list_meta
            self.settings_path, self.data_path = companion_paths(win.list_path)
            self.has_settings = os.path.exists(self.settings_path)
            self.install_result = None   # (ok, ng) / "skip"
            self.restore_lines = None    # [...] / "skip"
            self.running = False

            v = QVBoxLayout(self)
            self.steps = QLabel()
            self.steps.setWordWrap(True)
            v.addWidget(self.steps)
            self.stack = QStackedWidget()
            v.addWidget(self.stack, 1)

            # --- 0 はじめに
            p0 = QWidget()
            l0 = QVBoxLayout(p0)
            todo = len(win.checked_items())
            manual = [i["name"] for i in win.items if i["kind"] == "deb-local"
                      and win.state_of(win.row_of[(i["kind"], i["name"])])
                      != "インストール済み"]
            t = (f"<h3>前のパソコンの環境を、3つの手順で元に戻します</h3>"
                 f"リスト：{os.path.basename(win.list_path)}<br>"
                 f"（{meta.get('hostname', '?')} / {meta.get('os', '?')} / "
                 f"{meta.get('created', '?')} 作成）<br><br>"
                 f"<b>① アプリを入れる</b>　まだ入っていない {todo} 個<br>"
                 f"<b>② 設定とデータを戻す</b>　"
                 f"{'壁紙・ドック・辞書など' if self.has_settings else '保存されていません'}<br>"
                 f"<b>③ 仕上げ</b>　ログインし直して完了<br><br>"
                 "インターネットにつないだまま、パソコンを切らずに進めてください。")
            if manual:
                t += ("<br><br>※次のアプリは自動で入れられないので、後で手動で入れてください："
                      "<br>・" + "<br>・".join(manual))
            lab = QLabel(t)
            lab.setWordWrap(True)
            l0.addWidget(lab)
            gens = list_generations(win.list_path)
            if len(gens) > 1:
                row0 = QHBoxLayout()
                row0.addWidget(QLabel("どの時点に戻しますか："))
                self.gen = QComboBox()
                for label, path in gens:
                    self.gen.addItem(label, path)
                cur = os.path.abspath(win.list_path)
                for k in range(self.gen.count()):
                    if os.path.abspath(self.gen.itemData(k)) == cur:
                        self.gen.setCurrentIndex(k)
                self.gen.activated.connect(self.change_generation)
                row0.addWidget(self.gen, 1)
                l0.addLayout(row0)
            b_try = QPushButton("お試し：戻すと何が起きるか見る（何も変えません）")
            b_try.clicked.connect(win.preview)
            l0.addWidget(b_try, 0, Qt.AlignLeft)
            l0.addStretch(1)
            self.stack.addWidget(p0)

            # --- 1 アプリ
            p1 = QWidget()
            l1 = QVBoxLayout(p1)
            self.app_label = QLabel()
            self.app_label.setWordWrap(True)
            l1.addWidget(self.app_label)
            self.app_progress = QProgressBar()
            self.app_progress.setFormat("%v / %m")
            self.app_progress.hide()
            l1.addWidget(self.app_progress)
            self.app_now = QLabel()
            self.app_now.setWordWrap(True)
            l1.addWidget(self.app_now)
            row = QHBoxLayout()
            self.b_install = QPushButton("インストールを始める")
            self.b_install.setStyleSheet("font-weight: bold; padding: 6px 14px;")
            self.b_install.clicked.connect(self.do_install)
            self.b_retry = QPushButton("失敗したものをやり直す")
            self.b_retry.clicked.connect(self.do_retry)
            self.b_retry.hide()
            row.addWidget(self.b_install)
            row.addWidget(self.b_retry)
            row.addStretch(1)
            l1.addLayout(row)
            l1.addStretch(1)
            self.stack.addWidget(p1)

            # --- 2 設定とデータ
            p2 = QWidget()
            l2 = QVBoxLayout(p2)
            if self.has_settings:
                l2.addWidget(QLabel("<h3>② 設定とデータを戻す</h3>"))
                self.picker = RestorePicker(self.settings_path, self.data_path)
                l2.addWidget(self.picker, 1)
                self.b_apply = QPushButton("チェックしたものを戻す")
                self.b_apply.setStyleSheet("font-weight: bold; padding: 6px 14px;")
                self.b_apply.clicked.connect(self.do_restore)
                l2.addWidget(self.b_apply, 0, Qt.AlignLeft)
            else:
                self.picker = None
                lab = QLabel("<h3>② 設定とデータを戻す</h3>"
                             "このリストには、デスクトップの設定と個人データが"
                             "保存されていません（v0.4.0 より前に書き出したリストです）。"
                             "「次へ」で進んでください。")
                lab.setWordWrap(True)
                l2.addWidget(lab)
                l2.addStretch(1)
            self.restore_label = QLabel()
            self.restore_label.setWordWrap(True)
            l2.addWidget(self.restore_label)
            b_imp = QPushButton("🔑 大事なファイル（鍵など）も戻す…")
            b_imp.clicked.connect(lambda: RestoreImportantDialog(
                self, [os.path.dirname(win.list_path)]).exec())
            b_imp.setVisible(bool(find_important_backups([os.path.dirname(win.list_path)])))
            l2.addWidget(b_imp, 0, Qt.AlignLeft)
            self.stack.addWidget(p2)

            # --- 3 仕上げ
            p3 = QWidget()
            l3 = QVBoxLayout(p3)
            self.final = QLabel()
            self.final.setWordWrap(True)
            self.final.setTextInteractionFlags(Qt.TextSelectableByMouse)
            l3.addWidget(self.final)
            l3.addStretch(1)
            self.b_moji = QPushButton("日本語入力を設定する（もじ窓）")
            self.b_moji.clicked.connect(self.do_moji)
            self.b_moji.setVisible(needs_japanese_input(win.items))
            l3.addWidget(self.b_moji, 0, Qt.AlignLeft)
            self.b_logout = QPushButton("今すぐログアウトする")
            self.b_logout.clicked.connect(self.do_logout)
            l3.addWidget(self.b_logout, 0, Qt.AlignLeft)
            self.moji_proc = None
            self.stack.addWidget(p3)

            # --- 下のボタン
            nav = QHBoxLayout()
            self.b_skip = QPushButton("この手順をとばす")
            self.b_skip.clicked.connect(self.skip)
            self.b_back = QPushButton("戻る")
            self.b_back.clicked.connect(lambda: self.go(self.stack.currentIndex() - 1))
            self.b_next = QPushButton("次へ")
            self.b_next.setDefault(True)
            self.b_next.clicked.connect(self.next)
            nav.addWidget(self.b_skip)
            nav.addStretch(1)
            nav.addWidget(self.b_back)
            nav.addWidget(self.b_next)
            v.addLayout(nav)

            self.timer = QTimer(self)
            self.timer.timeout.connect(self.mirror)
            win.install_listeners.append(self.on_install_done)
            self.refresh_app_page()
            self.go(0)

        def change_generation(self, idx):
            path = self.gen.itemData(idx)
            if not path or os.path.abspath(path) == os.path.abspath(self.win.list_path):
                return
            win = self.win
            self.close()
            win.open_list(path)
            win.start_wizard()

        # ---- 画面の切り替え
        def go(self, i):
            i = max(0, min(3, i))
            self.stack.setCurrentIndex(i)
            names = ["はじめに", "① アプリを入れる", "② 設定とデータを戻す", "③ 仕上げ"]
            self.steps.setText("　→　".join(
                f"<b><u>{n}</u></b>" if k == i else
                (f"<span style='color:#2e7d32'>{n} ✓</span>" if k < i else
                 f"<span style='color:gray'>{n}</span>")
                for k, n in enumerate(names)))
            if i == 3:
                self.build_final()
            self.update_buttons()

        def update_buttons(self):
            i = self.stack.currentIndex()
            self.b_back.setEnabled(0 < i and not self.running)
            self.b_skip.setVisible(i in (1, 2))
            self.b_skip.setEnabled(not self.running)
            if i == 0:
                self.b_next.setText("はじめる")
            elif i == 3:
                self.b_next.setText("閉じる")
            else:
                self.b_next.setText("次へ")
            done1 = self.install_result is not None
            done2 = self.restore_lines is not None or not self.has_settings
            self.b_next.setEnabled(not self.running and (
                i == 0 or i == 3 or (i == 1 and done1) or (i == 2 and done2)))

        def next(self):
            i = self.stack.currentIndex()
            if i == 3:
                self.close()
                return
            self.go(i + 1)

        def skip(self):
            i = self.stack.currentIndex()
            if i == 1 and self.install_result is None:
                self.install_result = "skip"
            if i == 2 and self.restore_lines is None:
                self.restore_lines = "skip"
            self.go(i + 1)

        # ---- ① アプリ
        def refresh_app_page(self):
            todo = self.win.checked_items()
            repos = self.win.current_repos(todo)
            t = "<h3>① アプリを入れる</h3>"
            if self.install_result is None:
                if todo:
                    t += (f"まだ入っていないアプリ <b>{len(todo)} 個</b> を入れます。<br>"
                          "いらないものは、後ろの一覧でチェックをはずしてから始めてください。<br>"
                          "パスワードを1回だけ聞かれます。数が多いと時間がかかります。")
                    if repos:
                        t += ("<br><br>追加の入手先も登録します：<br>・" +
                              "<br>・".join(repo_label(r) for r in repos if r["file"]))
                    bad = self.win.unusable_repos()
                    if bad:
                        t += ("<br><br>次の入手先は、この Ubuntu では使えないので登録しません"
                              "（そこから入るアプリは失敗します）：<br>・" +
                              "<br>・".join(f"{repo_label(r)}（{why}）" for r, why in bad))
                    if any((i["kind"], i["name"]) in PRE_ROOT for i in todo):
                        t += ("<br><br>※動画・音楽コーデックは、Microsoft フォントの"
                              "利用規約に同意したものとして入れます。")
                else:
                    t += "入れるアプリはありません（全部入っています）。「次へ」で進んでください。"
                    self.install_result = (0, 0)
            self.app_label.setText(t)
            self.b_install.setVisible(self.install_result is None and bool(todo))

        def do_install(self):
            todo = self.win.checked_items()
            if not todo:
                self.refresh_app_page()
                self.update_buttons()
                return
            self.start(todo)

        def do_retry(self):
            todo = [it for r, it in enumerate(self.win.items)
                    if self.win.state_of(r) == "失敗"]
            if todo:
                self.start(todo)

        def start(self, todo):
            self.running = True
            self.b_install.hide()
            self.b_retry.hide()
            self.app_progress.show()
            self.app_progress.setMaximum(len(todo))
            self.app_progress.setValue(0)
            self.app_now.setText("パスワードの画面が出たら、入力してください。")
            self.update_buttons()
            self.win.start_install(todo)
            self.timer.start(400)

        def mirror(self):
            self.app_progress.setMaximum(max(1, self.win.total_count))
            self.app_progress.setValue(self.win.done_count)
            self.app_now.setText(self.win.info.text())

        def on_install_done(self, cancelled, ok, ng):
            self.timer.stop()
            self.running = False
            self.app_progress.setValue(self.win.done_count)
            if cancelled:
                self.app_now.setText("パスワード入力がキャンセルされました。"
                                     "もう一度「インストールを始める」を押してください。")
                self.app_progress.hide()
                self.b_install.show()
            else:
                prev = self.install_result if isinstance(self.install_result, tuple) else (0, 0)
                failed = sum(1 for r in range(len(self.win.items))
                             if self.win.state_of(r) == "失敗")
                self.install_result = (prev[0] + ok, failed)
                self.app_label.setText("<h3>① アプリを入れる</h3>")
                msg = f"終わりました。成功 {ok} 個 / 失敗 {failed} 個。"
                if failed:
                    msg += ("<br>失敗したものは「失敗したものをやり直す」で再挑戦できます。"
                            "うまくいかなければ、とばして先に進んでも大丈夫です。")
                    self.b_retry.show()
                else:
                    msg += "<br>「次へ」で設定とデータを戻します。"
                self.app_now.setText(msg)
            self.update_buttons()

        # ---- ② 設定とデータ
        def do_restore(self):
            if not self.picker.anything():
                QMessageBox.information(self, APP_NAME, "チェックが入っていません。")
                return
            self.restore_lines = self.picker.apply()
            self.b_apply.setEnabled(False)
            self.restore_label.setText("<b>戻しました。</b><br>" +
                                       "<br>".join(self.restore_lines))
            self.update_buttons()

        # ---- ③ 仕上げ
        def build_final(self):
            t = "<h3>③ 仕上げ</h3>"
            r = self.install_result
            if isinstance(r, tuple):
                t += f"アプリ：成功 {r[0]} 個"
                if r[1]:
                    fails = [it["name"] for k, it in enumerate(self.win.items)
                             if self.win.state_of(k) == "失敗"]
                    t += (f" / 失敗 {r[1]} 個<br>　入らなかったもの：" + "、".join(fails) +
                          "<br>　（後で「失敗したものをやり直す」で再挑戦できます）")
            else:
                t += "アプリ：とばしました"
            t += "<br>"
            if isinstance(self.restore_lines, list):
                bad = [l for l in self.restore_lines if l.startswith("✗")]
                t += (f"設定とデータ：{len(self.restore_lines) - len(bad)} 件を戻しました" +
                      ("<br>　" + "<br>　".join(bad) if bad else ""))
            elif self.has_settings:
                t += "設定とデータ：とばしました"
            manual = [i["name"] for i in self.win.items if i["kind"] == "deb-local"
                      and self.win.state_of(self.win.row_of[(i["kind"], i["name"])])
                      != "インストール済み"]
            if manual:
                t += "<br>手動で入れるもの：" + "、".join(manual)
            unav = [i.get("label") or i["name"] for i in self.win.items
                    if i.get("unavailable")]
            if unav:
                t += ("<br>このディストリでは入れられないもの（Snap 専用）：" +
                      "、".join(unav) + "<br>　（似たソフトは「定番カタログ」で探せます）")
            t += ("<br><br><b>最後に、一度ログアウトしてログインし直してください。</b><br>"
                  "壁紙やドック、日本語入力などの設定が、すべて反映されます。")
            self.final.setText(t)

        def do_moji(self):
            pkg = installed_mado(MOJI_REPO)
            if pkg:
                if not launch_package(pkg):
                    QMessageBox.information(self, APP_NAME,
                                            "もじ窓を開けませんでした。アプリの一覧から開いてください。")
                return
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                pkg = github_deb_package(MOJI_REPO)
            finally:
                QApplication.restoreOverrideCursor()
            if not pkg:
                msg = "もじ窓がまだ公開されていないか、インターネットにつながっていません。"
                if current_desktop() == "gnome":
                    ok, m = mozc_input()
                    msg += f"\n代わりに、Mozc を入力ソースに追加しました：{m}" if ok else ""
                QMessageBox.information(self, APP_NAME, msg)
                return
            ans = QMessageBox.question(
                self, APP_NAME, "日本語入力の設定を手伝う「もじ窓」を入れて開きます。\n"
                "パスワードを聞かれます。よろしいですか？")
            if ans != QMessageBox.Yes:
                return
            work = tempfile.mkdtemp(prefix="yomigaeri_moji_")
            os.chmod(work, 0o755)
            fetcher = os.path.join(work, "fetch.py")
            with open(fetcher, "w", encoding="utf-8") as f:
                f.write(GITHUB_FETCHER)
            script = os.path.join(work, "install.sh")
            with open(script, "w", encoding="utf-8") as f:
                f.write(build_install_script(
                    [{"kind": "github", "name": pkg, "repo": MOJI_REPO}],
                    fetcher, work))
            self.b_moji.setEnabled(False)
            self.b_moji.setText("もじ窓を入れています…")
            self.moji_proc = QProcess(self)

            def done(_code, _st):
                shutil.rmtree(work, ignore_errors=True)
                self.b_moji.setEnabled(True)
                self.b_moji.setText("日本語入力を設定する（もじ窓）")
                p = installed_mado(MOJI_REPO) or pkg
                if not launch_package(p):
                    QMessageBox.information(self, APP_NAME,
                                            "もじ窓を入れられませんでした。もう一度押してください。")
            self.moji_proc.finished.connect(done)
            self.moji_proc.start("pkexec", ["/bin/bash", script])

        def do_logout(self):
            if shutil.which("gnome-session-quit"):
                QProcess.startDetached("gnome-session-quit", ["--logout"])
            elif shutil.which("qdbus") and current_desktop() == "kde":
                QProcess.startDetached("qdbus", ["org.kde.ksmserver", "/KSMServer",
                                                 "logout", "1", "0", "0"])
            elif shutil.which("cinnamon-session-quit"):
                QProcess.startDetached("cinnamon-session-quit", ["--logout"])
            else:
                QMessageBox.information(self, APP_NAME,
                                        "右上のメニューからログアウトしてください。")

        def closeEvent(self, ev):
            if self.running:
                QMessageBox.information(self, APP_NAME,
                                        "インストール中です。終わるまで待ってください。")
                ev.ignore()
                return
            try:
                self.win.install_listeners.remove(self.on_install_done)
            except ValueError:
                pass
            ev.accept()

    def ask_password(parent, confirm=False, title="パスワード"):
        """パスワードを聞く（画面には ● で表示）。キャンセルなら空文字。"""
        pw, ok = QInputDialog.getText(
            parent, title, "大事なファイルの暗号化のパスワード：" if not confirm else
            "新しいパスワード（8文字以上がおすすめ）：", QLineEdit.Password)
        if not ok or not pw:
            return ""
        if confirm:
            pw2, ok = QInputDialog.getText(parent, title, "確認のため、もう一度入れてください：",
                                           QLineEdit.Password)
            if not ok:
                return ""
            if pw2 != pw:
                QMessageBox.warning(parent, APP_NAME, "2回のパスワードが違います。もう一度やり直してください。")
                return ""
        return pw

    class DestList(QWidget):
        """保存先の一覧（2か所以上）。"""
        def __init__(self, parent=None):
            super().__init__(parent)
            v = QVBoxLayout(self)
            v.setContentsMargins(0, 0, 0, 0)
            self.list = QListWidget()
            self.list.setMaximumHeight(110)
            v.addWidget(self.list)
            row = QHBoxLayout()
            b_add = QPushButton("保存先を追加…")
            b_add.clicked.connect(self.add)
            b_del = QPushButton("選んだ保存先を外す")
            b_del.clicked.connect(self.remove)
            row.addWidget(b_add)
            row.addWidget(b_del)
            row.addStretch(1)
            v.addLayout(row)
            for d in save_dests():
                self._row(d)

        def _row(self, d):
            ok = os.path.isdir(d)
            it = QListWidgetItem(("✓ " if ok else "⚠ ") + d +
                                 ("　（つながっています）" if ok else "　（見つかりません）"))
            it.setForeground(QColor("#2e7d32" if ok else "#c62828"))
            it.setData(Qt.UserRole, d)
            self.list.addItem(it)

        def dests(self):
            return [self.list.item(i).data(Qt.UserRole) for i in range(self.list.count())]

        def add(self):
            user = os.environ.get("USER", "")
            start = f"/media/{user}" if os.path.isdir(f"/media/{user}") else \
                os.path.expanduser("~")
            d = QFileDialog.getExistingDirectory(self, "保存先（外付け HDD・USB）", start)
            if not d or d in self.dests():
                return
            home = os.path.expanduser("~")
            if d == home or d.startswith(home + "/"):
                ans = QMessageBox.question(
                    self, APP_NAME, "この保存先はパソコンの中です。再インストールで消えてしまいます。\n"
                    "それでも追加しますか？（外付け HDD・USB がおすすめです）")
                if ans != QMessageBox.Yes:
                    return
            self._row(d)
            set_save_dests(self.dests())

        def remove(self):
            for it in self.list.selectedItems():
                self.list.takeItem(self.list.row(it))
            set_save_dests(self.dests())

    class ImportantDialog(QDialog):
        """大事なファイル（Android の鍵など）を選んで、保存先にバックアップする。"""
        def __init__(self, parent):
            super().__init__(parent)
            self.setWindowTitle("大事なファイルのバックアップ")
            self.imp = important_cfg()
            v = QVBoxLayout(self)
            lab = QLabel(
                "なくすと取り返しのつかないファイル（Android アプリの鍵 .jks、"
                "key.properties など）を、保存先（外付け HDD・USB）にコピーします。"
                "コピーしたあと、中身が元と同じかを確かめます。")
            lab.setWordWrap(True)
            v.addWidget(lab)
            v.addWidget(QLabel("<b>バックアップするもの</b>（ホームフォルダの中）"))
            self.list = QListWidget()
            v.addWidget(self.list, 1)
            for rel in self.imp["paths"]:
                self._add_row(rel)
            row = QHBoxLayout()
            for text, slot in (("🔍 鍵ファイルを探す", self.scan),
                               ("ファイルを追加…", self.add_file),
                               ("フォルダを追加…", self.add_folder),
                               ("選んだものを外す", self.remove)):
                b = QPushButton(text)
                b.clicked.connect(slot)
                row.addWidget(b)
            v.addLayout(row)
            v.addWidget(QLabel("<b>🔒 パスワードで守る</b>"))
            r2 = QHBoxLayout()
            self.enc = QCheckBox("パスワードで暗号化して保存する（おすすめ：USB をなくしても他人に使われません）")
            self.enc.setChecked(self.imp["encrypt"])
            self.enc.toggled.connect(self.toggle_enc)
            r2.addWidget(self.enc, 1)
            self.b_pw = QPushButton("パスワードを設定…")
            self.b_pw.clicked.connect(self.set_password)
            r2.addWidget(self.b_pw)
            v.addLayout(r2)
            self.pw_note = QLabel()
            self.pw_note.setWordWrap(True)
            v.addWidget(self.pw_note)
            v.addWidget(QLabel("<b>保存先</b>（ホーム画面の「保存する」と同じ。2か所以上にできます）"))
            self.dl = DestList()
            v.addWidget(self.dl)
            self.result = QLabel(f"前回：{self.imp['last'] or 'まだありません'}")
            self.result.setWordWrap(True)
            self.result.setTextInteractionFlags(Qt.TextSelectableByMouse)
            v.addWidget(self.result)
            row3 = QHBoxLayout()
            b_now = QPushButton("今すぐバックアップ")
            b_now.setStyleSheet("font-weight: bold; padding: 6px 14px;")
            b_now.clicked.connect(self.backup_now)
            b_res = QPushButton("バックアップから戻す…")
            b_res.clicked.connect(lambda: RestoreImportantDialog(self, self.dl.dests()).exec())
            b_close = QPushButton("閉じる")
            b_close.clicked.connect(self.accept)
            row3.addWidget(b_now)
            row3.addWidget(b_res)
            row3.addStretch(1)
            row3.addWidget(b_close)
            v.addLayout(row3)
            self.update_pw_note()
            self.resize(680, 640)

        def update_pw_note(self):
            on = self.enc.isChecked()
            self.b_pw.setEnabled(on)
            if not on:
                self.pw_note.setText("")
            elif keyring_get():
                self.pw_note.setText("✓ パスワードは、このパソコンのパスワード保管庫に預けてあります"
                                     "（自動で保存するときに使います）。")
            else:
                self.pw_note.setText("⚠ パスワードがまだ預けられていません。自動で保存するには"
                                     "「パスワードを設定…」で預けてください。"
                                     "預けない場合は、保存のたびにパスワードを聞きます。")

        def toggle_enc(self, on):
            imp = important_cfg()
            imp["encrypt"] = on
            save_important_cfg(imp)
            if on and not keyring_get():
                self.set_password()
            self.update_pw_note()

        def set_password(self):
            pw = ask_password(self, confirm=True, title="暗号化のパスワード")
            if not pw:
                return
            QMessageBox.information(
                self, APP_NAME, "このパスワードは、メモして大切に保管してください。\n"
                "忘れると、バックアップは誰にも（自分にも）開けなくなります。")
            if keyring_set(pw):
                self._pw = pw
            else:
                self._pw = pw
                QMessageBox.information(
                    self, APP_NAME, "パスワード保管庫が使えなかったので、預けられませんでした。"
                    "保存のたびにパスワードを聞きます。\n（sudo apt install libsecret-tools で使えるようになります）")
            self.update_pw_note()

        def _add_row(self, rel):
            home = os.path.expanduser("~")
            p = os.path.join(home, rel)
            size = human_size(path_size(p)) if os.path.exists(p) else "見つかりません"
            icon = "🔑 " if looks_sensitive(rel) else ("📁 " if os.path.isdir(p) else "📄 ")
            it = QListWidgetItem(icon + f"~/{rel}　（{size}）")
            it.setData(Qt.UserRole, rel)
            self.list.addItem(it)

        def paths(self):
            return [self.list.item(i).data(Qt.UserRole) for i in range(self.list.count())]

        def _add(self, path):
            home = os.path.expanduser("~")
            if not path:
                return
            path = os.path.abspath(path)
            if not path.startswith(home + "/"):
                QMessageBox.warning(self, APP_NAME, "ホームフォルダの中から選んでください。")
                return
            rel = os.path.relpath(path, home)
            if rel in self.paths():
                return
            size = path_size(path)
            if size > 2 * 1024 ** 3:
                ans = QMessageBox.question(
                    self, APP_NAME, f"{human_size(size)} あります。とても大きいですが追加しますか？")
                if ans != QMessageBox.Yes:
                    return
            self._add_row(rel)
            self.save()

        def add_file(self):
            self._add(QFileDialog.getOpenFileName(
                self, "バックアップするファイル", os.path.expanduser("~"))[0])

        def add_folder(self):
            self._add(QFileDialog.getExistingDirectory(
                self, "バックアップするフォルダ", os.path.expanduser("~")))

        def remove(self):
            for it in self.list.selectedItems():
                self.list.takeItem(self.list.row(it))
            self.save()

        def scan(self):
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                found = [r for r in scan_key_files() if r not in self.paths()]
            finally:
                QApplication.restoreOverrideCursor()
            if not found:
                QMessageBox.information(self, APP_NAME,
                                        "新しい鍵ファイルは見つかりませんでした。")
                return
            d = QDialog(self)
            d.setWindowTitle("見つかった鍵ファイル")
            dv = QVBoxLayout(d)
            dv.addWidget(QLabel("バックアップに加えるものにチェックを入れてください。"))
            boxes = []
            for r in found:
                note = ("　← デバッグ用の鍵。Flutter の初期設定ではリリース版もこれで署名されます"
                        if r == ".android/debug.keystore" else "")
                cb = QCheckBox("~/" + r + note)
                cb.setChecked(True)
                boxes.append((r, cb))
                dv.addWidget(cb)
            bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
            bb.accepted.connect(d.accept)
            bb.rejected.connect(d.reject)
            dv.addWidget(bb)
            if d.exec() == QDialog.Accepted:
                for r, cb in boxes:
                    if cb.isChecked():
                        self._add_row(r)
                self.save()

        def save(self):
            imp = important_cfg()
            imp.update({"paths": self.paths(), "encrypt": self.enc.isChecked()})
            save_important_cfg(imp)

        def backup_now(self):
            self.save()
            if not self.paths():
                QMessageBox.information(self, APP_NAME, "バックアップするものを追加してください。")
                return
            dests = [d for d in self.dl.dests() if os.path.isdir(d)]
            if not dests:
                QMessageBox.warning(self, APP_NAME,
                                    "つながっている保存先がありません。外付け HDD・USB を挿すか、"
                                    "「保存先を追加…」で選んでください。")
                return
            pw = None
            if self.enc.isChecked():
                pw = keyring_get() or getattr(self, "_pw", "") or \
                    ask_password(self, title="暗号化のパスワード")
                if not pw:
                    return
            lines = []
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                for d in dests:
                    ok, bad, root = backup_important(d, self.paths(), password=pw)
                    lines.append((f"✓ {ok} 個" + ("を暗号化して保存し、開けることを確かめました"
                                                  if self.enc.isChecked() else
                                                  "をコピーして、中身が元と同じことを確かめました")
                                  if not bad else "✗ " + "　".join(bad)) + f"\n　保存先：{root}")
            finally:
                QApplication.restoreOverrideCursor()
            if len(dests) < 2:
                lines.append("\n※できれば保存先を2か所（USB と外付け HDD など）にしておくと安心です。")
            msg = "\n".join(lines)
            self.result.setText(msg)
            QMessageBox.information(self, APP_NAME, msg)

    class RestoreImportantDialog(QDialog):
        """バックアップした大事なファイルを、元の場所へ戻す。"""
        ST = {"same": ("✓ 同じものがあります", "#2e7d32"),
              "missing": ("ありません（戻します）", "#1565c0"),
              "differ": ("中身が違います（今のものを残して戻します）", "#e65100"),
              "broken": ("✗ バックアップが壊れています", "#c62828"),
              "locked": ("🔒 パスワードで暗号化されています", "#555555")}

        def __init__(self, parent, extra=()):
            super().__init__(parent)
            self.setWindowTitle("大事なファイルを戻す")
            self.tmp = None
            self.files_root = None
            v = QVBoxLayout(self)
            row = QHBoxLayout()
            row.addWidget(QLabel("バックアップ："))
            self.combo = QComboBox()
            for p in find_important_backups(list(extra) + save_dests() +
                                            [important_cfg()["dest"]]):
                self.combo.addItem(p, p)
            self.combo.currentIndexChanged.connect(self.load)
            row.addWidget(self.combo, 1)
            b = QPushButton("選ぶ…")
            b.clicked.connect(self.pick)
            row.addWidget(b)
            v.addLayout(row)
            self.info = QLabel()
            self.info.setWordWrap(True)
            v.addWidget(self.info)
            self.b_unlock = QPushButton("🔓 パスワードを入れて開く…")
            self.b_unlock.clicked.connect(self.unlock)
            v.addWidget(self.b_unlock, 0, Qt.AlignLeft)
            self.area = QListWidget()
            v.addWidget(self.area, 1)
            bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Close)
            bb.button(QDialogButtonBox.Ok).setText("チェックしたものを元の場所に戻す")
            bb.accepted.connect(self.restore)
            bb.rejected.connect(self.reject)
            v.addWidget(bb)
            self.resize(700, 500)
            self.load()

        def cleanup(self):
            if self.tmp:
                shutil.rmtree(self.tmp, ignore_errors=True)
            self.tmp = None
            self.files_root = None

        def done(self, r):
            self.cleanup()
            super().done(r)

        def pick(self):
            d = QFileDialog.getExistingDirectory(
                self, "「よみがえり大事なファイル_…」のフォルダを選んでください",
                os.path.expanduser("~"))
            if d and os.path.isfile(os.path.join(d, "manifest.json")):
                self.combo.addItem(d, d)
                self.combo.setCurrentIndex(self.combo.count() - 1)
            elif d:
                QMessageBox.warning(self, APP_NAME, "大事なファイルのバックアップではないようです。")

        def unlock(self):
            root = self.combo.currentData()
            if not root:
                return
            pw = keyring_get() or ask_password(self, title="バックアップを開く")
            if not pw:
                return
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                self.cleanup()
                self.tmp = decrypt_important(root, pw)
                self.files_root = os.path.join(self.tmp, "files")
            except Exception as e:
                QApplication.restoreOverrideCursor()
                QMessageBox.warning(self, APP_NAME, f"開けませんでした：{e}")
                return
            QApplication.restoreOverrideCursor()
            self.load(keep=True)

        def load(self, *_a, keep=False):
            if not keep:
                self.cleanup()
            self.area.clear()
            root = self.combo.currentData()
            self.b_unlock.hide()
            if not root:
                self.info.setText("バックアップが見つかりません。外付け HDD・USB を挿して、"
                                  "「選ぶ…」でフォルダを選んでください。")
                return
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                man, status = important_status(root, self.files_root)
            finally:
                QApplication.restoreOverrideCursor()
            enc = man.get("encrypted")
            self.info.setText(f"{man.get('hostname', '?')} で {man.get('created', '?')} に"
                              "バックアップしたものです。" +
                              ("（パスワードで暗号化されています）" if enc else ""))
            self.b_unlock.setVisible(bool(enc and not self.files_root))
            for rel, files in status:
                worst = "same"
                for _f, st in files:
                    if st in ("broken", "locked") or (st == "differ" and worst not in
                                                       ("broken", "locked")) or \
                            (st == "missing" and worst == "same"):
                        worst = st
                text, color = self.ST[worst] if files else ("（空）", "#777")
                it = QListWidgetItem(f"~/{rel}　{len(files)} 個　{text}")
                it.setData(Qt.UserRole, rel)
                if worst != "locked":
                    it.setFlags(it.flags() | Qt.ItemIsUserCheckable)
                    it.setCheckState(Qt.Checked if worst in ("missing", "differ") else Qt.Unchecked)
                it.setForeground(QColor(color))
                self.area.addItem(it)

        def restore(self):
            root = self.combo.currentData()
            rels = [self.area.item(i).data(Qt.UserRole) for i in range(self.area.count())
                    if self.area.item(i).flags() & Qt.ItemIsUserCheckable and
                    self.area.item(i).checkState() == Qt.Checked]
            if not root or not rels:
                QMessageBox.information(self, APP_NAME,
                                        "戻すものにチェックを入れてください。"
                                        "（暗号化されているときは、先にパスワードを入れて開いてください）")
                return
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                done, kept, bad = restore_important(root, rels, self.files_root)
            finally:
                QApplication.restoreOverrideCursor()
            msg = f"✓ {done} 個を元の場所に戻して、中身を確かめました。"
            if kept:
                msg += f"\n中身が違った {kept} 個は、今のものを「〜.yomigaeri-old」として残しました。"
            if bad:
                msg += "\n✗ うまくいかなかったもの：\n" + "\n".join(bad)
            QMessageBox.information(self, APP_NAME, msg)
            self.load(keep=True)

    class SaveDialog(QDialog):
        """今のパソコンを保存する（リスト・設定・データ・大事なファイルをまとめて）。"""
        def __init__(self, parent):
            super().__init__(parent)
            self.setWindowTitle("今のパソコンを保存する")
            cfg = load_config()
            auto = cfg.get("auto_export", {})
            v = QVBoxLayout(self)
            head = QLabel("<h3>💾 今のパソコンを保存する</h3>"
                          "入れているアプリ、デスクトップの設定、個人データ、ブックマーク、"
                          "大事なファイル（鍵など）を、まとめて保存します。<br>"
                          "保存先は外付け HDD や USB メモリがおすすめです。"
                          "<b>2か所にしておくと、どちらかが壊れても安心です。</b>")
            head.setWordWrap(True)
            v.addWidget(head)
            v.addWidget(QLabel("<b>保存先</b>（つながっているところすべてに保存します）"))
            self.dl = DestList()
            v.addWidget(self.dl)
            v.addWidget(QLabel("<b>保存するもの</b>"))
            c_list = QCheckBox("アプリの一覧・デスクトップの設定・個人データ・ブックマーク")
            c_list.setChecked(True)
            c_list.setEnabled(False)
            v.addWidget(c_list)
            r2 = QHBoxLayout()
            self.c_imp = QCheckBox()
            self.update_imp_label()
            b_imp = QPushButton("選ぶ…")
            b_imp.clicked.connect(self.edit_imp)
            r2.addWidget(self.c_imp, 1)
            r2.addWidget(b_imp)
            v.addLayout(r2)
            b_data = QPushButton("保存する個人データを選ぶ…")
            b_data.clicked.connect(lambda: DataChoiceDialog(self).exec())
            v.addWidget(b_data, 0, Qt.AlignLeft)
            v.addWidget(QLabel("<b>自動で保存</b>"))
            r3 = QHBoxLayout()
            self.c_auto = QCheckBox("保存先がつながっていれば、自動で保存する")
            self.c_auto.setChecked(auto.get("enabled", False))
            self.period = QComboBox()
            self.period.addItem("毎週", "weekly")
            self.period.addItem("毎日", "daily")
            self.period.setCurrentIndex(1 if auto.get("period") == "daily" else 0)
            r3.addWidget(self.c_auto)
            r3.addWidget(self.period)
            r3.addStretch(1)
            v.addLayout(r3)
            self.result = QLabel()
            self.result.setWordWrap(True)
            self.result.setTextInteractionFlags(Qt.TextSelectableByMouse)
            v.addWidget(self.result)
            v.addStretch(1)
            r4 = QHBoxLayout()
            self.b_save = QPushButton("💾 保存する")
            self.b_save.setStyleSheet("font-weight: bold; padding: 8px 20px; font-size: 15px;")
            self.b_save.clicked.connect(self.save)
            b_close = QPushButton("閉じる")
            b_close.clicked.connect(self.accept)
            r4.addWidget(self.b_save)
            r4.addStretch(1)
            r4.addWidget(b_close)
            v.addLayout(r4)
            self.resize(640, 600)

        def update_imp_label(self):
            imp = important_cfg()
            n = len(imp["paths"])
            self.c_imp.setText((f"大事なファイル（鍵など） {n} 個" +
                                ("　🔒 パスワードで暗号化" if imp["encrypt"] else ""))
                               if n else "大事なファイル（鍵など）　※まだ選ばれていません")
            self.c_imp.setEnabled(bool(n))
            self.c_imp.setChecked(bool(n))

        def edit_imp(self):
            ImportantDialog(self).exec()
            self.update_imp_label()

        def save(self):
            dests = self.dl.dests()
            live = [d for d in dests if os.path.isdir(d)]
            if not live:
                QMessageBox.warning(self, APP_NAME,
                                    "つながっている保存先がありません。外付け HDD・USB を挿すか、"
                                    "「保存先を追加…」で選んでください。")
                return
            pw = None
            imp = important_cfg()
            if self.c_imp.isChecked() and imp["encrypt"]:
                pw = keyring_get() or ask_password(self, title="暗号化のパスワード")
                if not pw:
                    return
            self.b_save.setEnabled(False)
            self.result.setText("保存しています…")
            QApplication.setOverrideCursor(Qt.WaitCursor)
            QApplication.processEvents()
            lines = []
            try:
                for d, ok, ls in save_all(dests, password=pw,
                                          with_important=self.c_imp.isChecked()):
                    lines.append(f"<b>{'✓' if ok else '⚠'} {d}</b>")
                    lines += ["　" + x for x in ls]
                on = self.c_auto.isChecked()
                cfg = load_config()
                old = cfg.get("auto_export", {})
                if on or old.get("enabled"):
                    okk, msg = set_auto_export(on, live[0], self.period.currentData())
                    if not okk:
                        lines.append("✗ " + msg)
                    cfg = load_config()
                    cfg["auto_export"] = {"enabled": on, "folder": live[0],
                                          "period": self.period.currentData()}
                    save_config(cfg)
                    lines.append(("✓ 自動で保存：" + self.period.currentText())
                                 if on else "自動で保存：オフ")
                    if on and imp["encrypt"] and not keyring_get():
                        lines.append("⚠ 暗号化のパスワードが預けられていないので、自動保存では"
                                     "大事なファイルを保存できません（「選ぶ…」→「パスワードを設定…」）")
            finally:
                QApplication.restoreOverrideCursor()
                self.b_save.setEnabled(True)
            if len(dests) < 2:
                lines.append("<br>※保存先を2か所にしておくと、どちらかが壊れても安心です。")
            lines.append("再インストールのあとは、ホーム画面の「🔄 元に戻す」から戻せます。")
            self.result.setText("<br>".join(lines))

    class HealthDialog(QDialog):
        """保存の健康診断。"""
        def __init__(self, parent):
            super().__init__(parent)
            self.setWindowTitle("保存の健康診断")
            v = QVBoxLayout(self)
            v.addWidget(QLabel("<h3>🩺 保存の健康診断</h3>保存したものが壊れていないか、"
                               "本当に戻せるかを確かめます。"))
            self.view = QTextBrowser()
            v.addWidget(self.view, 1)
            row = QHBoxLayout()
            b = QPushButton("もう一度診断する")
            b.clicked.connect(self.run)
            c = QPushButton("閉じる")
            c.clicked.connect(self.accept)
            row.addWidget(b)
            row.addStretch(1)
            row.addWidget(c)
            v.addLayout(row)
            self.resize(680, 520)
            self.run()

        def run(self):
            dests = save_dests()
            if not dests:
                self.view.setHtml("保存先がまだありません。ホーム画面の「💾 今のパソコンを保存する」"
                                  "から保存してください。")
                return
            pw = None
            if important_cfg()["encrypt"] and not keyring_get() and any(
                    is_encrypted_backup(os.path.join(d, important_dirname())) for d in dests
                    if os.path.isdir(d)):
                pw = ask_password(self, title="暗号化した大事なファイルも確かめる") or None
            QApplication.setOverrideCursor(Qt.WaitCursor)
            html, total = [], {"ok": 0, "warn": 0, "ng": 0}
            try:
                for d in dests:
                    res = check_backup(d, pw)
                    html.append(f"<h4>📁 {d}</h4><ul>")
                    for mark, text in res:
                        total[mark] += 1
                        color = {"ok": "#2e7d32", "warn": "#e65100", "ng": "#c62828"}[mark]
                        icon = {"ok": "✓", "warn": "⚠", "ng": "✗"}[mark]
                        html.append(f"<li style='color:{color}'>{icon} {text}</li>")
                    html.append("</ul>")
            finally:
                QApplication.restoreOverrideCursor()
            if total["ng"]:
                head = (f"<p style='color:#c62828'><b>✗ 問題が {total['ng']} 件あります。"
                        "「保存する」で保存しなおしてください。</b></p>")
            elif total["warn"]:
                head = "<p style='color:#e65100'><b>⚠ 気をつけたいことがあります。</b></p>"
            else:
                head = "<p style='color:#2e7d32'><b>✓ すべて元気です。安心して入れ直せます。</b></p>"
            if len(dests) < 2:
                head += "<p>※保存先が1か所だけです。2か所にしておくと、もっと安心です。</p>"
            self.view.setHtml(head + "".join(html))
            cfg = load_config()
            cfg["last_health"] = datetime.datetime.now().isoformat(timespec="seconds")
            cfg["last_health_result"] = "ng" if total["ng"] else ("warn" if total["warn"] else "ok")
            save_config(cfg)

    class SetDialog(QDialog):
        """もう1台を同じ環境に：個人データを除いた「セット」を作る。"""
        def __init__(self, parent):
            super().__init__(parent)
            self.setWindowTitle("もう1台を同じ環境に")
            v = QVBoxLayout(self)
            lab = QLabel("<h3>🖥 もう1台を同じ環境にする</h3>"
                         "このパソコンのアプリと設定を「セット」にして、事務所のパソコンなど"
                         "別のパソコンを同じ環境にそろえます。<br>"
                         "<b>個人データ・ブックマーク・大事なファイル（鍵）は入れません。</b>")
            lab.setWordWrap(True)
            v.addWidget(lab)
            form = QFormLayout()
            self.name = QLineEdit("事務所用")
            form.addRow("セットの名前", self.name)
            row = QHBoxLayout()
            user = os.environ.get("USER", "")
            self.folder = QLineEdit((save_dests() or [""])[0])
            b = QPushButton("選ぶ…")
            b.clicked.connect(lambda: self.folder.setText(
                QFileDialog.getExistingDirectory(
                    self, "セットを置く場所（USB など）",
                    self.folder.text() or (f"/media/{user}" if os.path.isdir(f"/media/{user}")
                                           else os.path.expanduser("~")))
                or self.folder.text()))
            row.addWidget(self.folder, 1)
            row.addWidget(b)
            form.addRow("置く場所", row)
            v.addLayout(form)
            self.c_apps = QCheckBox("入れているアプリ（Snap・apt・Flatpak・窓シリーズなど）")
            self.c_apps.setChecked(True)
            self.c_apps.setEnabled(False)
            self.c_desk = QCheckBox("デスクトップの設定（ドック・見た目・ショートカットなど）")
            self.c_desk.setChecked(True)
            self.c_repo = QCheckBox("追加の入手先（Chrome などの登録）")
            self.c_repo.setChecked(True)
            for c in (self.c_apps, self.c_desk, self.c_repo):
                v.addWidget(c)
            self.result = QLabel()
            self.result.setWordWrap(True)
            self.result.setTextInteractionFlags(Qt.TextSelectableByMouse)
            v.addWidget(self.result)
            v.addStretch(1)
            r2 = QHBoxLayout()
            mk = QPushButton("🖥 セットを作る")
            mk.setStyleSheet("font-weight: bold; padding: 8px 18px;")
            mk.clicked.connect(self.make)
            c = QPushButton("閉じる")
            c.clicked.connect(self.accept)
            r2.addWidget(mk)
            r2.addStretch(1)
            r2.addWidget(c)
            v.addLayout(r2)
            self.resize(600, 460)

        def make(self):
            folder = self.folder.text().strip()
            if not folder or not os.path.isdir(folder):
                QMessageBox.warning(self, APP_NAME, "置く場所を選んでください。")
                return
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                sf, path, n = make_set(folder, self.name.text() or "セット",
                                       desktop=self.c_desk.isChecked(),
                                       repos=self.c_repo.isChecked())
            except Exception as e:
                QApplication.restoreOverrideCursor()
                QMessageBox.critical(self, APP_NAME, f"作れませんでした：{e}")
                return
            QApplication.restoreOverrideCursor()
            self.result.setText(
                f"✓ セットを作りました（アプリ {n} 個）<br>{sf}<br><br>"
                "<b>そろえたいパソコンでは：</b><br>"
                "1. このフォルダを USB などで持っていく<br>"
                f"2. フォルダを開いて、端末で <code>bash {RESTORE_SCRIPT}</code> を実行<br>"
                "3. よみがえり窓が入って、かんたん復元が始まります<br>"
                "（よみがえり窓が入っていれば、ホーム画面の「🔄 元に戻す」からも選べます）")

    class UsageDialog(QDialog):
        """よみがえり.sh の使い方を見せる。"""
        def __init__(self, parent):
            super().__init__(parent)
            self.setWindowTitle("よみがえり.sh の使い方")
            self.resize(640, 600)
            v = QVBoxLayout(self)
            t = QPlainTextEdit(USAGE_TEXT)
            t.setReadOnly(True)
            f = t.font(); f.setPointSize(f.pointSize() + 1); t.setFont(f)
            v.addWidget(t)
            v.addWidget(QLabel("この説明は、保存先のフォルダにも"
                               f"「{USAGE_NAME}」として入っています。"))
            row = QHBoxLayout()
            cp = QPushButton("コマンドをコピー（bash よみがえり.sh）")
            cp.clicked.connect(lambda: QApplication.clipboard()
                               .setText(f"bash {RESTORE_SCRIPT}"))
            row.addWidget(cp)
            row.addStretch(1)
            ok = QPushButton("閉じる")
            ok.clicked.connect(self.accept)
            row.addWidget(ok)
            v.addLayout(row)

    class HomePage(QWidget):
        """ホーム画面：3つの大きなボタンと、今の状態。"""
        def __init__(self, win):
            super().__init__()
            self.win = win
            v = QVBoxLayout(self)
            v.setContentsMargins(30, 20, 30, 20)
            title = QLabel(f"<h1>🪟 {APP_NAME}</h1>"
                           "Ubuntu を入れ直しても、すぐに元どおり。")
            v.addWidget(title)
            self.status = QLabel()
            self.status.setWordWrap(True)
            self.status.setTextFormat(Qt.RichText)
            self.status.setStyleSheet("QLabel { background: palette(base);"
                                      " border: 1px solid palette(mid); border-radius: 8px;"
                                      " padding: 10px 14px; font-size: 14px; }")
            v.addWidget(self.status)
            v.addSpacing(10)
            for icon, title_, sub, slot in (
                    ("💾", "今のパソコンを保存する", "ふだんはこれ。アプリ・設定・データ・大事な鍵をまとめて保存",
                     self.do_save),
                    ("🔄", "元に戻す", "Ubuntu を入れ直したあとに。案内どおりに進めるだけ",
                     self.do_restore),
                    ("🛒", "ソフトを探して入れる", "定番ソフトと窓シリーズを、選んでまとめて入れる",
                     self.do_catalog)):
                b = QPushButton(f"{icon}  {title_}\n      {sub}")
                b.setMinimumHeight(78)
                b.setCursor(Qt.PointingHandCursor)
                b.setStyleSheet("QPushButton { text-align: left; padding: 10px 18px;"
                                " font-size: 17px; border-radius: 10px;"
                                " border: 1px solid palette(mid); background: palette(base); }"
                                "QPushButton:hover { border: 2px solid palette(highlight); }")
                b.clicked.connect(slot)
                v.addWidget(b)
            v.addStretch(1)
            row = QHBoxLayout()
            for text, slot in (("🩺 保存の健康診断", lambda: (HealthDialog(self.win).exec(),
                                                          self.refresh())),
                               ("🖥 もう1台を同じ環境に", lambda: SetDialog(self.win).exec()),
                               ("❓ よみがえり.sh の使い方", lambda: UsageDialog(self.win).exec())):
                bb = QPushButton(text)
                bb.setCursor(Qt.PointingHandCursor)
                bb.setStyleSheet("QPushButton { padding: 6px 14px; font-size: 14px; }")
                bb.clicked.connect(slot)
                row.addWidget(bb)
            row.addStretch(1)
            adv = QPushButton("⚙ くわしい操作（今までの画面）")
            adv.setFlat(True)
            adv.setCursor(Qt.PointingHandCursor)
            adv.clicked.connect(win.go_advanced)
            row.addWidget(adv)
            row.addStretch(1)
            v.addLayout(row)
            self.refresh()

        def refresh(self):
            cfg = load_config()
            auto = cfg.get("auto_export", {})
            imp = important_cfg(cfg)
            ok_c, warn_c = "#2e7d32", "#c62828"
            lines = []
            last = cfg.get("last_success")
            days = stale_days(cfg)
            limit = int(cfg.get("notify_days", DEFAULT_NOTIFY_DAYS))
            if not last:
                lines.append(f"<span style='color:{warn_c}'>⚠ まだ一度も保存していません。"
                             "「💾 今のパソコンを保存する」から始めましょう</span>")
            elif days is not None and days >= limit:
                lines.append(f"<span style='color:{warn_c}'>⚠ 最後に保存したのは "
                             f"{human_ago(last)}です。保存しなおしましょう</span>")
            else:
                lines.append(f"<span style='color:{ok_c}'>✓ 最後に保存したのは "
                             f"{human_ago(last)}</span>")
            dests = save_dests(cfg)
            dl = cfg.get("dest_last", {})
            for d in dests:
                when = human_ago(dl[d]) if d in dl else "まだ"
                if os.path.isdir(d):
                    lines.append(f"<span style='color:{ok_c}'>✓ 保存先がつながっています</span>"
                                 f"　<small>{d}（{when}）</small>")
                else:
                    lines.append(f"<span style='color:#e65100'>・保存先が見つかりません"
                                 f"（USB や外付け HDD を挿すと保存できます）</span>"
                                 f"　<small>{d}（{when}）</small>")
            if len(dests) == 1:
                lines.append("・保存先は1か所です（2か所にするともっと安心）")
            if cfg.get("last_health_result") == "ng":
                lines.append(f"<span style='color:{warn_c}'>⚠ 前回の健康診断で問題がありました。"
                             "保存しなおしてください</span>")
            if auto.get("enabled"):
                per = "毎日" if auto.get("period") == "daily" else "毎週"
                lines.append(f"<span style='color:{ok_c}'>✓ 自動で保存：{per}</span>")
            else:
                lines.append("・自動で保存：オフ")
            if imp["paths"]:
                lines.append(f"<span style='color:{ok_c}'>✓ 大事なファイル {len(imp['paths'])} 個を"
                             f"守っています" + ("（🔒 暗号化）" if imp["encrypt"] else "") +
                             f"</span>　<small>前回 {imp['last'] or 'まだ'}</small>")
            else:
                lines.append("・大事なファイル（鍵など）：まだ選ばれていません")
            self.status.setText("<br>".join(lines))

        def do_save(self):
            SaveDialog(self.win).exec()
            self.refresh()

        def do_restore(self):
            lists = find_lists()
            path = ""
            if lists:
                d = QDialog(self)
                d.setWindowTitle("元に戻す")
                dv = QVBoxLayout(d)
                dv.addWidget(QLabel("<h3>🔄 どのリストから戻しますか？</h3>"
                                    "見つかった保存（新しい順）です。"))
                lw = QListWidget()
                for p in lists:
                    t = datetime.datetime.fromtimestamp(os.path.getmtime(p))
                    it = QListWidgetItem(f"{t:%Y-%m-%d %H:%M}　{os.path.basename(p)}\n　{os.path.dirname(p)}")
                    it.setData(Qt.UserRole, p)
                    lw.addItem(it)
                lw.setCurrentRow(0)
                dv.addWidget(lw, 1)
                bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
                bb.button(QDialogButtonBox.Ok).setText("これで戻す")
                other = bb.addButton("ほかの場所から選ぶ…", QDialogButtonBox.ActionRole)
                chosen = {}
                other.clicked.connect(lambda: (chosen.update(other=True), d.accept()))
                bb.accepted.connect(d.accept)
                bb.rejected.connect(d.reject)
                lw.itemDoubleClicked.connect(lambda _i: d.accept())
                dv.addWidget(bb)
                d.resize(560, 360)
                if d.exec() != QDialog.Accepted:
                    return
                if not chosen.get("other") and lw.currentItem():
                    path = lw.currentItem().data(Qt.UserRole)
            if not path:
                path, _ = QFileDialog.getOpenFileName(
                    self, "保存したリスト（よみがえりリスト_….json）を選んでください",
                    os.path.expanduser("~"), "よみがえりリスト (*.json)")
            if not path:
                return
            self.win.open_list(path)
            if self.win.list_path:
                self.win.start_wizard()

        def do_catalog(self):
            self.win.go_advanced()
            self.win.open_catalog()

    class MainWindow(QMainWindow):
        def __init__(self):
            super().__init__()
            self.setWindowTitle(f"{APP_NAME} v{APP_VERSION}")
            self.resize(1120, 700)
            self.items = []
            self.row_of = {}
            self.mode = "list"       # list / catalog
            self.proc = None
            self.work_dir = ""
            self.done_count = self.total_count = 0
            self.ok_count = self.ng_count = 0
            self.succeeded = []
            self.list_path = ""
            self.list_meta = {}
            self.dirty = False
            self._buf = ""
            self.install_listeners = []
            self.wizard = None
            self._repo_check = {}
            self._build_ui()
            self._set_info("「① 今のアプリを書き出す」「② リストを開く」"
                           "「定番カタログ」のどれかから始めてください。")
            cfg = load_config()
            if cfg.get("auto_export", {}).get("enabled"):
                days = stale_days(cfg)
                limit = int(cfg.get("notify_days", DEFAULT_NOTIFY_DAYS))
                if days is None or days >= limit:
                    self._set_info(
                        "⚠ 自動書き出しが" + (f" {days} 日間" if days else "") +
                        "成功していません。保存先の USB を挿すか、「自動書き出し…」で"
                        "保存先を確かめてください。\n前回: " + cfg.get("last_export", "なし"))

        # ---- 画面づくり
        def _build_ui(self):
            tb1 = QToolBar("基本")
            tb1.setMovable(False)
            self.addToolBar(tb1)
            self.addToolBarBreak()
            tb2 = QToolBar("そのほか")
            tb2.setMovable(False)
            self.addToolBar(tb2)
            self.acts = []
            tb = tb1

            def act(text, slot):
                a = QAction(text, self)
                a.triggered.connect(slot)
                tb.addAction(a)
                tb.addSeparator()
                self.acts.append(a)
                return a

            act("🏠 ホーム", self.go_home)
            act("かんたん復元（おすすめ）", self.wizard_action)
            act("① 今のアプリを書き出す", self.export_list)
            act("② リストを開く", self.open_list_dialog)
            act("③ 選んだものをまとめてインストール", self.install_selected)
            act("失敗したものをやり直す", self.retry_failed)
            tb = tb2
            act("定番カタログ", self.open_catalog)
            act("設定とデータを戻す…", self.restore_dialog)
            act("バックアップする個人データ…", self.data_choice_dialog)
            act("大事なファイル…", lambda: ImportantDialog(self).exec())
            act("自動書き出し…", self.auto_export_dialog)
            act("リストを保存", self.save_list)
            act("お試し（確認だけ）", self.preview)
            act("前回との違い…", self.show_diff)

            central = QWidget()
            v = QVBoxLayout(central)
            self.info = QLabel()
            self.info.setWordWrap(True)
            v.addWidget(self.info)

            row = QHBoxLayout()
            self.search = QLineEdit()
            self.search.setPlaceholderText("名前でしぼりこみ…")
            self.search.textChanged.connect(self.apply_filter)
            row.addWidget(self.search, 1)
            self.kind_boxes = {}
            for k in ("snap", "apt", "flatpak", "github", "deb-local"):
                cb = QCheckBox(KIND_LABEL[k])
                cb.setChecked(True)
                cb.toggled.connect(self.apply_filter)
                self.kind_boxes[k] = cb
                row.addWidget(cb)
            v.addLayout(row)

            row2 = QHBoxLayout()
            self.set_combo = QComboBox()
            self.set_combo.addItem(SET_HINT)
            self.set_combo.activated.connect(self.apply_set)
            row2.addWidget(self.set_combo)
            b_save_set = QPushButton("チェックをセットとして保存…")
            b_save_set.clicked.connect(self.save_set)
            row2.addWidget(b_save_set)
            row2.addStretch(1)
            for text, slot in (
                    ("表示中を全部選ぶ", lambda: self.set_all_checked(True)),
                    ("全部はずす", lambda: self.set_all_checked(False)),
                    ("GitHub の場所を設定…",
                     lambda: self.edit_github(self.table.currentRow(), 0, True))):
                b = QPushButton(text)
                b.clicked.connect(slot)
                row2.addWidget(b)
            v.addLayout(row2)

            splitter = QSplitter(Qt.Vertical)
            self.table = QTableWidget(0, 5)
            self.table.setHorizontalHeaderLabels(
                ["選ぶ", "種類", "名前", "説明", "状態"])
            h = self.table.horizontalHeader()
            for c, mode in ((COL_CHECK, QHeaderView.ResizeToContents),
                            (COL_KIND, QHeaderView.ResizeToContents),
                            (COL_NAME, QHeaderView.Interactive),
                            (COL_DESC, QHeaderView.Stretch),
                            (COL_STATE, QHeaderView.ResizeToContents)):
                h.setSectionResizeMode(c, mode)
            self.table.setColumnWidth(COL_NAME, 320)
            self.table.verticalHeader().setVisible(False)
            self.table.setSelectionBehavior(QTableWidget.SelectRows)
            self.table.setEditTriggers(QTableWidget.NoEditTriggers)
            self.table.cellDoubleClicked.connect(self.edit_github)
            splitter.addWidget(self.table)

            self.log = QPlainTextEdit()
            self.log.setReadOnly(True)
            self.log.setMaximumBlockCount(5000)
            f = QFont("Monospace")
            f.setStyleHint(QFont.TypeWriter)
            self.log.setFont(f)
            self.log.setPlaceholderText("インストール中の細かい記録がここに出ます")
            splitter.addWidget(self.log)
            splitter.setSizes([460, 160])
            v.addWidget(splitter, 1)

            self.progress = QProgressBar()
            self.progress.setFormat("%v / %m")
            self.progress.setMaximum(1)
            self.progress.setValue(0)
            v.addWidget(self.progress)
            self.adv = central
            self.toolbars = [tb1, tb2]
            self.home = HomePage(self)
            self.pages = QStackedWidget()
            self.pages.addWidget(self.home)
            self.pages.addWidget(self.adv)
            self.setCentralWidget(self.pages)
            self.go_home()

        def _set_info(self, text):
            self.info.setText(text)

        def go_home(self):
            self.pages.setCurrentWidget(self.home)
            for tb in self.toolbars:
                tb.hide()
            self.home.refresh()

        def go_advanced(self):
            self.pages.setCurrentWidget(self.adv)
            for tb in self.toolbars:
                tb.show()

        def _busy(self, busy):
            for a in self.acts:
                a.setEnabled(not busy)

        # ---- 表
        def fill_table(self, items, mode="list"):
            self.mode = mode
            self.items = items
            self.row_of = {}
            inst = installed_sets()
            if mode == "catalog":
                cats = []
                for i in items:
                    if i.get("category") not in cats:
                        cats.append(i.get("category"))
                items.sort(key=lambda i: cats.index(i.get("category")))
            else:
                order = {"snap": 0, "flatpak": 1, "apt": 2, "github": 3,
                         "deb-local": 4}
                items.sort(key=lambda i: (order.get(i["kind"], 9), i["name"]))
            self.table.setRowCount(len(items))
            for r, it in enumerate(items):
                self.row_of[(it["kind"], it["name"])] = r
                self.set_row(r, it, is_installed(it, inst))
            self.refresh_sets()
            self.apply_filter()

        def set_row(self, r, it, installed):
            kind, name = it["kind"], it["name"]
            chk = QTableWidgetItem()
            if it.get("unavailable") and not installed:
                chk.setFlags(Qt.ItemIsEnabled)
                state = "入れられません"
            elif kind == "deb-local":
                chk.setFlags(Qt.ItemIsEnabled)
                state = ("インストール済み" if installed else
                         "GitHub の場所を設定してください")
            else:
                chk.setFlags(Qt.ItemIsEnabled | Qt.ItemIsUserCheckable)
                if self.mode == "catalog":
                    chk.setCheckState(Qt.Unchecked)
                else:
                    chk.setCheckState(Qt.Unchecked if installed else Qt.Checked)
                state = "インストール済み" if installed else "未インストール"
            self.table.setItem(r, COL_CHECK, chk)
            self.table.setItem(r, COL_KIND, QTableWidgetItem(KIND_LABEL[kind]))
            label = it.get("label") or name
            if it.get("label"):
                label += f"  ({name})"
            if kind == "snap" and it.get("classic"):
                label += "  [classic]"
            if kind == "github":
                label += f"   ← github.com/{it['repo']}"
            name_item = QTableWidgetItem(label)
            if kind in ("github", "deb-local"):
                name_item.setToolTip("ダブルクリックで GitHub の場所を変更できます")
            self.table.setItem(r, COL_NAME, name_item)
            desc = it.get("desc", "")
            if it.get("from_snap"):
                desc = f"（Snap の {it['from_snap']} の代わりの Flatpak 版）" + desc
            if it.get("unavailable") and not installed:
                desc = it["unavailable"] + ("　" + desc if desc else "")
            act = POST_USER.get((kind, name))
            if act:
                desc += ("　" if desc else "") + f"［後で {POST_USER_LABEL[act]}］"
            d = QTableWidgetItem(desc)
            d.setToolTip(desc)
            self.table.setItem(r, COL_DESC, d)
            self.set_state(r, state)

        def set_state(self, row, text):
            item = QTableWidgetItem(text)
            color = {"インストール済み": "#2e7d32", "完了": "#2e7d32",
                     "失敗": "#c62828", "インストール中…": "#1565c0",
                     "待ち": "#6d6d6d"}.get(text)
            if color:
                item.setForeground(QColor(color))
            if text == "インストール中…":
                item.setFont(QFont("", -1, QFont.Bold))
            self.table.setItem(row, COL_STATE, item)

        def state_of(self, row):
            it = self.table.item(row, COL_STATE)
            return it.text() if it else ""

        def apply_filter(self):
            word = self.search.text().strip().lower()
            for r, it in enumerate(self.items):
                text = (it["name"] + " " + it.get("label", "") + " " +
                        it.get("desc", "")).lower()
                show = self.kind_boxes[it["kind"]].isChecked() and \
                    (not word or word in text)
                self.table.setRowHidden(r, not show)

        def set_all_checked(self, on):
            for r in range(self.table.rowCount()):
                if self.table.isRowHidden(r):
                    continue
                c = self.table.item(r, COL_CHECK)
                if c.flags() & Qt.ItemIsUserCheckable:
                    c.setCheckState(Qt.Checked if on else Qt.Unchecked)

        def checked_items(self):
            out = []
            for r, it in enumerate(self.items):
                c = self.table.item(r, COL_CHECK)
                if c.flags() & Qt.ItemIsUserCheckable and \
                        c.checkState() == Qt.Checked:
                    out.append(it)
            return out

        # ---- セット
        def refresh_sets(self):
            self.set_combo.clear()
            self.set_combo.addItem(SET_HINT)
            names = []
            for it in self.items:
                for s in it.get("sets", []):
                    if s not in names:
                        names.append(s)
            for s in names:
                self.set_combo.addItem(f"{s}（カタログ）", ("catalog", s))
            for s in load_config().get("custom_sets", {}):
                self.set_combo.addItem(f"{s}（自分のセット）", ("custom", s))

        def apply_set(self, index):
            data = self.set_combo.itemData(index)
            self.set_combo.setCurrentIndex(0)
            if not data:
                return
            kind, name = data
            if kind == "catalog":
                keys = {(i["kind"], i["name"]) for i in self.items
                        if name in i.get("sets", [])}
            else:
                members = load_config().get("custom_sets", {}).get(name, [])
                # 表にないものは足す
                have = set(self.row_of)
                extra = [dict(m) for m in members
                         if (m["kind"], m["name"]) not in have]
                if extra:
                    checked = {(i["kind"], i["name"])
                               for i in self.checked_items()}
                    self.fill_table(self.items + extra, self.mode)
                    for k in checked:
                        self._check(k, True)
                keys = {(m["kind"], m["name"]) for m in members}
            n = 0
            for k in keys:
                r = self.row_of.get(k)
                if r is not None and self.state_of(r) != "インストール済み":
                    self._check(k, True)
                    n += 1
            rows = sorted(self.row_of[k] for k in keys if k in self.row_of)
            if rows:
                self.table.scrollToItem(self.table.item(rows[0], COL_NAME),
                                        QAbstractItemView.PositionAtTop)
            self._set_info(f"セット「{name}」のうち、まだ入っていない {n} 個に"
                           "チェックを入れました。")

        def _check(self, key, on):
            r = self.row_of.get(key)
            if r is None:
                return
            c = self.table.item(r, COL_CHECK)
            if c.flags() & Qt.ItemIsUserCheckable:
                c.setCheckState(Qt.Checked if on else Qt.Unchecked)

        def save_set(self):
            items = self.checked_items()
            if not items:
                QMessageBox.information(self, APP_NAME,
                                        "チェックが入っているものがありません。")
                return
            name, ok = QInputDialog.getText(
                self, "セットとして保存",
                f"チェックした {len(items)} 個をセットにします。名前を入れてください。")
            name = name.strip()
            if not ok or not name:
                return
            keep = ("kind", "name", "channel", "classic", "origin", "repo",
                    "label", "desc")
            cfg = load_config()
            cfg.setdefault("custom_sets", {})[name] = [
                {k: i[k] for k in keep if k in i} for i in items]
            save_config(cfg)
            self.refresh_sets()
            self._set_info(f"セット「{name}」を保存しました。"
                           "「セットで選ぶ」からいつでも呼び出せます。")

        # ---- GitHub の場所
        def edit_github(self, row, _col, ask=False):
            if not (0 <= row < len(self.items)) or \
                    self.items[row]["kind"] not in ("github", "deb-local"):
                if ask:
                    QMessageBox.information(
                        self, APP_NAME, "種類が「DEBファイル」か「GitHub」の行を"
                                        "1つクリックしてから押してください。")
                return
            it = self.items[row]
            text, ok = QInputDialog.getText(
                self, "GitHub の場所",
                f"「{it['name']}」を配布している GitHub の場所を入力してください。\n"
                "例: kenjiiida-commits/Soramado  または  https://github.com/…\n"
                "（空にすると設定を消します）", text=it.get("repo", ""))
            if not ok:
                return
            repo = parse_github(text)
            if text.strip() and not repo:
                QMessageBox.warning(self, APP_NAME,
                                    "「持ち主/リポジトリ名」の形で入力してください。")
                return
            del self.row_of[(it["kind"], it["name"])]
            cfg = load_config()
            gh_map = cfg.setdefault("github_map", {})
            if repo:
                it["kind"], it["repo"] = "github", repo
                gh_map[it["name"]] = repo
            else:
                it["kind"] = "deb-local"
                it.pop("repo", None)
                gh_map.pop(it["name"], None)
            save_config(cfg)     # 自動書き出しでも使えるように覚えておく
            self.row_of[(it["kind"], it["name"])] = row
            self.set_row(row, it, it["name"] in installed_dpkg_names())
            self.apply_filter()
            if self.mode == "list":
                self.dirty = True
                self._set_info("GitHub の場所を変えました（次からの書き出しにも使います）。"
                               "このリストにも残すには「リストを保存」してください。")

        # ---- ① 書き出し
        def export_list(self):
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                items, filtered = collect_items()
            finally:
                QApplication.restoreOverrideCursor()
            if not items:
                QMessageBox.warning(self, APP_NAME, "アプリが見つかりませんでした。")
                return
            default = os.path.expanduser(
                f"~/よみがえりリスト_{platform.node()}_"
                f"{datetime.date.today():%Y%m%d}.json")
            path, _ = QFileDialog.getSaveFileName(
                self, "リストの保存先（USBメモリやクラウドがおすすめ）",
                default, "よみがえりリスト (*.json)")
            if not path:
                return
            if not path.endswith(".json"):
                path += ".json"
            self.list_meta = new_meta()
            self.list_meta["repos"] = collect_repos()
            self.fill_table(items, "list")
            if not self.write_list(path):
                return
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                extra = export_extras(path)
            except Exception as e:
                extra = f"設定・データの書き出しに失敗しました: {e}"
            finally:
                QApplication.restoreOverrideCursor()
            counts = {k: sum(1 for i in items if i["kind"] == k)
                      for k in KIND_LABEL}
            msg = (f"書き出しました：{path}\n"
                   f"Snap {counts['snap']}個 / apt {counts['apt']}個 / "
                   f"Flatpak {counts['flatpak']}個 / GitHub {counts['github']}個 / "
                   f"DEBファイル {counts['deb-local']}個 / "
                   f"追加の入手先 {len([r for r in self.list_meta['repos'] if r['file']])}個\n"
                   f"{extra}\n"
                   f"同じフォルダに復元スクリプト「{RESTORE_SCRIPT}」も作りました。")
            if not filtered:
                msg += ("\n※最初から入っていたパッケージの記録が見つからなかったため、"
                        "apt には元々入っていたものも含まれています。")
            self._set_info(msg)
            QMessageBox.information(
                self, APP_NAME,
                msg + "\n\nリストと復元スクリプトを USBメモリやクラウドにコピーしておけば、"
                      f"再インストール後に「bash {RESTORE_SCRIPT}」だけで元に戻せます。")

        def write_list(self, path):
            try:
                write_list_file(path, self.items, self.list_meta or new_meta())
            except Exception as e:
                QMessageBox.critical(self, APP_NAME, f"保存できませんでした。\n{e}")
                return False
            self.list_path = path
            self.dirty = False
            return True

        def save_list(self):
            if not self.items:
                QMessageBox.information(self, APP_NAME, "保存するリストがありません。")
                return
            if self.mode == "catalog":
                items = self.checked_items()
                if not items:
                    QMessageBox.information(
                        self, APP_NAME, "カタログでは、チェックしたものだけを"
                                        "リストとして保存します。チェックを入れてください。")
                    return
            path, _ = QFileDialog.getSaveFileName(
                self, "リストを保存", self.list_path or os.path.expanduser(
                    "~/よみがえりリスト.json"), "よみがえりリスト (*.json)")
            if not path:
                return
            if not path.endswith(".json"):
                path += ".json"
            if self.mode == "catalog":
                try:
                    write_list_file(path, self.checked_items(), new_meta())
                except Exception as e:
                    QMessageBox.critical(self, APP_NAME, f"保存できませんでした。\n{e}")
                    return
                self._set_info(f"チェックしたものを保存しました：{path}")
            elif self.write_list(path):
                self._set_info(f"保存しました：{path}（復元スクリプトも更新しました）")

        # ---- ② 読み込み
        def open_list_dialog(self):
            path, _ = QFileDialog.getOpenFileName(
                self, "よみがえりリストを開く", os.path.expanduser("~"),
                "よみがえりリスト (*.json);;すべてのファイル (*)")
            if path:
                self.open_list(path)

        def open_list(self, path):
            try:
                with open(path, encoding="utf-8") as f:
                    data = json.load(f)
                items = [i for i in data["items"]
                         if i.get("kind") in KIND_LABEL and i.get("name")]
            except Exception as e:
                QMessageBox.critical(self, APP_NAME,
                                     f"リストを読み込めませんでした。\n{e}")
                return
            items, conv, bad = adapt_for_system(items)
            self.go_advanced()
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                self.fill_table(items, "list")
            finally:
                QApplication.restoreOverrideCursor()
            self.adapt_note = ""
            if conv or bad:
                self.adapt_note = (
                    f"\nこのパソコンでは Snap が使えないので、{conv} 個を Flatpak 版に"
                    f"置きかえました。" + (f"{bad} 個は代わりが見つからず、入れられません。"
                                     if bad else ""))
            old_desk = data.get("desktop", "")
            if old_desk and old_desk != current_desktop():
                self.adapt_note += (
                    f"\n前のパソコンは {DESKTOP_NAME.get(old_desk, old_desk)}、今は "
                    f"{DESKTOP_NAME.get(current_desktop())} です。デスクトップの設定は、"
                    "今のデスクトップで使えるものだけ戻します。")
            self.list_path = path
            self.dirty = False
            self.list_meta = {k: data.get(k, "?")
                              for k in ("created", "hostname", "os")}
            self.list_meta["repos"] = data.get("repos", [])
            n = len(self.checked_items())
            self._set_info(
                f"{os.path.basename(path)}（{data.get('hostname', '?')} / "
                f"{data.get('os', '?')} / {data.get('created', '?')} 作成）\n"
                f"まだ入っていない {n} 個にチェックを入れました。"
                "いらないものはチェックをはずして「③」を押してください。"
                + ("\nインストールが終わったら「設定とデータを戻す…」で、"
                   "デスクトップの設定と個人データも戻せます。"
                   if os.path.exists(companion_paths(path)[0]) else "")
                + self.adapt_note)

        # ---- 定番カタログ
        def open_catalog(self):
            if self.dirty and not self.confirm_discard():
                return
            QApplication.setOverrideCursor(Qt.WaitCursor)
            self._set_info("カタログを読み込んでいます…（窓シリーズの最新版を確認中）")
            QApplication.processEvents()
            try:
                items, missing = load_catalog()
            except Exception as e:
                QApplication.restoreOverrideCursor()
                QMessageBox.critical(self, APP_NAME,
                                     f"カタログを読み込めませんでした。\n{e}")
                return
            QApplication.restoreOverrideCursor()
            items, _conv, _bad = adapt_for_system(items)
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                self.fill_table(items, "catalog")
            finally:
                QApplication.restoreOverrideCursor()
            self.list_path = ""
            n = sum(1 for r in range(len(items))
                    if self.state_of(r) != "インストール済み")
            self._set_info(
                f"定番カタログ：{len(items)} 個のうち {n} 個がまだ入っていません。\n"
                "ほしいものにチェックを入れるか、「セットで選ぶ」からまとめて選んで、"
                "「③」を押してください。"
                "「窓シリーズ全部」のセットで、作者の自作ソフトをまとめて選べます。"
                + (f"\n※GitHub から確認できなかったもの：{'、'.join(missing)}"
                   "（インターネットにつながっているか確かめてください）" if missing else ""))

        def confirm_discard(self):
            ans = QMessageBox.question(
                self, APP_NAME, "リストの変更が保存されていません。保存しますか？",
                QMessageBox.Save | QMessageBox.Discard | QMessageBox.Cancel)
            if ans == QMessageBox.Cancel:
                return False
            if ans == QMessageBox.Save:
                self.save_list()
            self.dirty = False
            return True

        # ---- 自動書き出し
        def auto_export_dialog(self):
            AutoExportDialog(self).exec()

        # ---- ③ インストール
        def install_selected(self):
            targets = self.checked_items()
            if not targets:
                QMessageBox.information(self, APP_NAME,
                                        "チェックが入っているものがありません。")
                return
            extra = ""
            acts = {POST_USER[k] for k in
                    ((i["kind"], i["name"]) for i in targets) if k in POST_USER}
            if acts:
                extra = "\n\n終わったあとに次の設定もします：\n・" + \
                    "\n・".join(POST_USER_LABEL[a] for a in acts)
            repos = self.current_repos(targets)
            if repos:
                extra += ("\n\n追加の入手先も登録します：\n・" +
                          "\n・".join(repo_label(r) for r in repos if r["file"]))
            if any((i["kind"], i["name"]) in PRE_ROOT for i in targets):
                extra += ("\n\n※動画・音楽コーデックは、Microsoftフォントの"
                          "利用規約に同意したものとして入れます。")
            ans = QMessageBox.question(
                self, APP_NAME,
                f"{len(targets)} 個をインストールします。\n"
                "このあとパスワードを1回だけ聞かれます。よろしいですか？\n\n"
                "（数が多いと時間がかかります。途中でパソコンを切らないでください）"
                + extra)
            if ans == QMessageBox.Yes:
                self.start_install(targets)

        def migrated_repos(self):
            old = self.list_meta.get("codename", "")
            new = os_codename()
            return [migrate_repo(r, old, new) for r in self.list_meta.get("repos", [])
                    if r.get("file") or r.get("keys")]

        def unusable_repos(self):
            """この Ubuntu で使えない入手先 [(repo, 理由)]（結果は覚えておく）。"""
            bad = []
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                for r in self.migrated_repos():
                    if not r.get("file"):
                        continue
                    key = r["content"]
                    if key not in self._repo_check:
                        self._repo_check[key] = check_repo(r)
                    ok, why = self._repo_check[key]
                    if ok is False:
                        bad.append((r, why))
            finally:
                QApplication.restoreOverrideCursor()
            return bad

        def current_repos(self, targets):
            if self.mode != "list" or not any(i["kind"] == "apt" for i in targets):
                return []
            bad = {r["content"] for r, _ in self.unusable_repos()}
            return [r for r in self.migrated_repos() if r.get("content") not in bad]

        def preview(self):
            if self.mode != "list" or not self.list_path:
                QMessageBox.information(self, APP_NAME,
                                        "先に「② リストを開く」で、戻したいリストを開いてください。")
                return
            todo = self.checked_items()
            settings_path, data_path = companion_paths(self.list_path)
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                html = preview_report(
                    todo, self.migrated_repos() if any(i["kind"] == "apt" for i in todo)
                    else [], settings_path, data_path, self.list_meta.get("codename", ""))
            finally:
                QApplication.restoreOverrideCursor()
            html_dialog(self, "お試し（何も変えていません）", html)

        def show_diff(self):
            cfg = load_config()
            folder = cfg.get("auto_export", {}).get("folder", "")
            start = os.path.join(folder, auto_list_name()) if folder and \
                os.path.exists(os.path.join(folder, auto_list_name())) else \
                (self.list_path or os.path.expanduser("~"))
            path, _ = QFileDialog.getOpenFileName(
                self, "くらべるリスト（前回の書き出し）を選んでください", start,
                "よみがえりリスト (*.json)")
            if not path:
                return
            try:
                with open(path, encoding="utf-8") as f:
                    old = json.load(f)
            except Exception as e:
                QMessageBox.critical(self, APP_NAME, f"読み込めませんでした。\n{e}")
                return
            QApplication.setOverrideCursor(Qt.WaitCursor)
            try:
                now, _ = collect_items()
            finally:
                QApplication.restoreOverrideCursor()
            added, removed = diff_items(old.get("items", []), now)

            def block(title, items):
                if not items:
                    return f"<b>{title}：なし</b><br>"
                by = {}
                for it in items:
                    by.setdefault(KIND_LABEL.get(it["kind"], it["kind"]), []).append(it["name"])
                return (f"<b>{title}：{len(items)} 個</b><br>" +
                        "".join(f"　{k}：" + "、".join(v) + "<br>" for k, v in by.items()))
            html = (f"<h3>{old.get('created', '?')} の書き出しとくらべて</h3>" +
                    block("➕ 増えたアプリ", added) + "<br>" +
                    block("➖ 消したアプリ", removed))
            html_dialog(self, "前回との違い", html)

        def wizard_action(self):
            if self.mode != "list" or not self.list_path:
                path, _ = QFileDialog.getOpenFileName(
                    self, "元に戻したいリストを選んでください", os.path.expanduser("~"),
                    "よみがえりリスト (*.json)")
                if not path:
                    return
                self.open_list(path)
                if not self.list_path:
                    return
            self.start_wizard()

        def start_wizard(self):
            if self.wizard and self.wizard.isVisible():
                self.wizard.raise_()
                return
            self.wizard = RestoreWizard(self)
            self.wizard.show()

        def data_choice_dialog(self):
            DataChoiceDialog(self).exec()

        def restore_dialog(self):
            if not self.list_path or self.mode != "list":
                path, _ = QFileDialog.getOpenFileName(
                    self, "戻したいリストを選んでください", os.path.expanduser("~"),
                    "よみがえりリスト (*.json)")
                if not path:
                    return
            else:
                path = self.list_path
            settings_path, data_path = companion_paths(path)
            if not os.path.exists(settings_path):
                QMessageBox.information(
                    self, APP_NAME, "このリストには設定とデータが保存されていません。\n"
                    "（v0.4.0 より前に書き出したリストです）")
                return
            RestoreDialog(self, settings_path, data_path).exec()

        def retry_failed(self):
            targets = [it for r, it in enumerate(self.items)
                       if self.state_of(r) == "失敗"]
            if not targets:
                QMessageBox.information(self, APP_NAME, "失敗したものはありません。")
                return
            self.start_install(targets)

        def start_install(self, targets):
            if shutil.which("pkexec") is None:
                QMessageBox.critical(self, APP_NAME,
                                     "pkexec が見つかりません（policykit-1 が必要です）。")
                return
            self.work_dir = tempfile.mkdtemp(prefix="yomigaeri_")
            os.chmod(self.work_dir, 0o755)
            fetcher = os.path.join(self.work_dir, "fetch_github_deb.py")
            with open(fetcher, "w", encoding="utf-8") as f:
                f.write(GITHUB_FETCHER)
            script = os.path.join(self.work_dir, "install.sh")
            with open(script, "w", encoding="utf-8") as f:
                f.write(build_install_script(targets, fetcher, self.work_dir,
                                             self.current_repos(targets)))

            for it in targets:
                self.set_state(self.row_of[(it["kind"], it["name"])], "待ち")
            self.done_count = self.ok_count = self.ng_count = 0
            self.succeeded = []
            self.total_count = len(targets)
            self.progress.setMaximum(self.total_count)
            self.progress.setValue(0)
            self.log.clear()
            self._busy(True)
            self._set_info("インストールしています…（パスワードの画面が出たら入力してください）")

            self.proc = QProcess(self)
            self.proc.setProcessChannelMode(QProcess.MergedChannels)
            self.proc.readyReadStandardOutput.connect(self.on_output)
            self.proc.finished.connect(self.on_finished)
            self._buf = ""
            self.proc.start("pkexec", ["/bin/bash", script])

        def on_output(self):
            self._buf += bytes(self.proc.readAllStandardOutput()).decode(
                "utf-8", errors="replace")
            while "\n" in self._buf:
                line, self._buf = self._buf.split("\n", 1)
                self.handle_line(line.rstrip("\r"))

        def handle_line(self, line):
            if not line.startswith("##"):
                if line.strip():
                    self.log.appendPlainText(line)
                return
            parts = line[2:].split(" ", 2)
            tag = parts[0]
            if tag == "INFO":
                self._set_info(line[7:])
                self.log.appendPlainText("▶ " + line[7:])
                return
            if tag == "DONE" or len(parts) < 3:
                return
            kind, name = parts[1], parts[2]
            row = self.row_of.get((kind, name))
            if row is None:
                return
            if tag == "START":
                self.set_state(row, "インストール中…")
                self.table.scrollToItem(self.table.item(row, COL_NAME))
                self._set_info(f"インストール中：{name}"
                               f"（{self.done_count + 1} / {self.total_count}）")
                self.log.appendPlainText(f"▶ {name} をインストールしています")
            elif tag in ("OK", "NG"):
                ok = tag == "OK"
                self.set_state(row, "完了" if ok else "失敗")
                self.table.item(row, COL_CHECK).setCheckState(
                    Qt.Unchecked if ok else Qt.Checked)
                self.done_count += 1
                if ok:
                    self.ok_count += 1
                    self.succeeded.append((kind, name))
                else:
                    self.ng_count += 1
                self.progress.setValue(self.done_count)

        def on_finished(self, code, _status):
            self.on_output()
            self._busy(False)
            shutil.rmtree(self.work_dir, ignore_errors=True)
            if code in (126, 127) and self.done_count == 0:
                self._set_info("パスワード入力がキャンセルされたので、何もしませんでした。")
                for r in range(len(self.items)):
                    if self.state_of(r) == "待ち":
                        self.set_state(r, "未インストール")
                for cb in list(self.install_listeners):
                    cb(True, 0, 0)
                return
            # インストール後の設定（自分の設定）
            notes = []
            done_acts = set()
            for key in self.succeeded:
                act = POST_USER.get(key)
                if act and act not in done_acts:
                    done_acts.add(act)
                    ok, m = USER_ACTIONS[act]()
                    line = f"{POST_USER_LABEL[act]}：{m}"
                    notes.append(("✓ " if ok else "✗ ") + line)
                    self.log.appendPlainText("▶ " + line)
            msg = f"終わりました。成功 {self.ok_count} 個 / 失敗 {self.ng_count} 個"
            if notes:
                msg += "\n" + "\n".join(notes)
            if self.ng_count:
                msg += ("\n失敗したものは「失敗したものをやり直す」で再挑戦できます。"
                        "何度も失敗する場合は下の記録を見てください"
                        "（PPA など追加の入手先が必要なソフトの可能性があります）。")
            self._set_info(msg)
            if self.install_listeners:
                for cb in list(self.install_listeners):
                    cb(False, self.ok_count, self.ng_count)
            else:
                QMessageBox.information(self, APP_NAME, msg)

        def closeEvent(self, ev):
            if self.proc and self.proc.state() != QProcess.NotRunning:
                QMessageBox.warning(self, APP_NAME,
                                    "インストール中です。終わるまで待ってください。")
                ev.ignore()
                return
            if self.dirty and not self.confirm_discard():
                ev.ignore()
                return
            ev.accept()

    app = QApplication(sys.argv[:1])
    app.setApplicationName(APP_NAME)
    app.setDesktopFileName("yomigaeri-mado")
    w = MainWindow()
    w.show()
    if open_path:
        w.open_list(open_path)
        if wizard and w.list_path:
            w.start_wizard()
    return app.exec()


def main():
    ap = argparse.ArgumentParser(prog="yomigaeri-mado", description=APP_NAME)
    ap.add_argument("--export", metavar="フォルダ",
                    help="画面を出さずにリストと復元スクリプトを書き出す")
    ap.add_argument("--open", metavar="リスト.json",
                    help="リストを開いた状態で起動する")
    ap.add_argument("--restore", metavar="リスト.json",
                    help="リストを開いて、かんたん復元を始める")
    ap.add_argument("--export-all", action="store_true",
                    help="画面を出さずに、つながっている保存先すべてに保存する（自動保存用）")
    ap.add_argument("--backup-important", action="store_true",
                    help="画面を出さずに、大事なファイルをバックアップする")
    ap.add_argument("--version", action="version",
                    version=f"{APP_NAME} {APP_VERSION}")
    args = ap.parse_args()
    if args.export_all:
        sys.exit(cli_export_all())
    if args.export:
        sys.exit(cli_export(os.path.expanduser(args.export)))
    if args.backup_important:
        imp = important_cfg()
        ok, bad, root = backup_important(imp["dest"])
        print(f"{ok} 個をバックアップしました: {root}")
        for b in bad:
            print(b, file=sys.stderr)
        sys.exit(1 if bad else 0)
    sys.exit(run_gui(args.restore or args.open, wizard=bool(args.restore)))


if __name__ == "__main__":
    main()
