"""Z3 archives. Public and private downloads require a reviewed pin. Release qualification can also pass a verified same-run build."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from urllib.parse import quote
import xml.etree.ElementTree as XML
import zipfile

if __package__:
    from . import z3_cmake as cm
else:
    import z3_cmake as cm

PINS = Path(__file__).with_name("z3-pins.json")
BUCKET = "talia-z3-cache"
LIMIT = 2 * 1024**3
AUTH = ("R2_ACCOUNT_ID", "R2_ACCESS_KEY_ID", "R2_SECRET_ACCESS_KEY")
credentials = {k: os.environ.pop(k, "") for k in AUTH} if __name__ == "__main__" else os.environ


def error_reason(error):
    reason = str(error) if type(error) is ValueError else type(error).__name__
    return reason if reason.isprintable() else type(error).__name__


def invalid_fields():
    return {name: "invalid" if credentials.get(name) else "missing" for name in AUTH
            if not re.fullmatch(r"[0-9a-f]{64}" if name == "R2_SECRET_ACCESS_KEY" else r"[0-9a-f]{32}",
                                credentials.get(name, ""))}


def identity(source, profile, lookup=None):
    """Shortlist one download. CMake still checks every define before use."""
    if profile not in ("release", "debug"):
        raise ValueError("unknown Z3 profile")
    defs = [f"-DCMAKE_{lang}_COMPILER={os.environ.get(var) or shutil.which(default) or default}"
            for lang, var, default in (("C", "CC", "cc"), ("CXX", "CXX", "c++"))]
    key = cm.key_of(source, defs, None)
    if not key:
        raise ValueError("missing or dirty Z3 checkout")
    name = "/".join((platform.system().lower(), platform.machine(), profile,
                     hashlib.sha256(key.encode()).hexdigest()))
    if not re.fullmatch(r"(linux|darwin)/[A-Za-z0-9_]+/(debug|release)/[a-f0-9]{64}", name):
        raise ValueError("unsupported Z3 platform")
    fields = {label: value[:16] for label, value in cm.fields(key).items()}
    if lookup is not None:
        lookup.update(archive=name, inputs=fields)
    print(f"Archive identity `{name}`. Input hashes " +
          ", ".join(f"{label} `{value}`" for label, value in fields.items()))
    return name


def request(path, options, *, upload=False, limit=LIMIT):
    invalid = invalid_fields()
    if invalid:
        fields = ", ".join(f"{k} {v}" for k, v in invalid.items())
        raise ValueError(f"missing or invalid R2 credentials ({fields})")
    account, access, secret = (credentials[k] for k in AUTH)
    url = f"https://{account}.r2.cloudflarestorage.com/{BUCKET}/{path}"
    cmd = ["curl", "-q", "--silent", "--fail", "--connect-timeout", "5",
           "--max-time", "300" if upload else "90", "--aws-sigv4", "aws:amz:auto:s3",
           "--config", "-", "--max-filesize", str(limit), "--write-out", "%{http_code}"]
    try:
        subprocess.run(cmd + options + [url], input=f'user = "{access}:{secret}"\n', text=True,
                       capture_output=True, check=True,
                       env={k: v for k, v in os.environ.items() if not k.startswith("R2_")})
    except subprocess.CalledProcessError as error:
        status = f"HTTP {error.stdout}" if re.fullmatch("[1-5][0-9]{2}", error.stdout or "") else f"curl {error.returncode}"
        raise ValueError(f"private transfer failed ({status})") from None


def transfer(name, checksum, archive, *, upload=False):
    if not isinstance(checksum, str) or not re.fullmatch(r"[0-9a-f]{64}", checksum):
        raise ValueError("invalid Z3 pin")
    options = ["--output", str(archive)]
    if upload:
        options = ["--upload-file", str(archive), "--header", f"x-amz-content-sha256: {checksum}",
                   "--header", "If-None-Match: *"]
    request(f"{name}/{checksum}.zip", options, upload=upload)


def pending(name):
    """An unreviewed object may prevent a duplicate build. It can never authorize reuse."""
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "objects.xml"
        prefix = quote(name + "/", safe="")
        try:
            request(f"?list-type=2&max-keys=1&prefix={prefix}", ["--output", str(path)], limit=65536)
        except ValueError as error:
            raise ValueError(f"Cannot list {BUCKET}. Check publisher ListObjectsV2 "
                             f"(s3:ListBucket) permission and credentials. {error}") from None
        root = XML.parse(path).getroot()
        count = root.findtext("{*}KeyCount")
        if root.tag.split("}")[-1] != "ListBucketResult" or count not in ("0", "1"):
            raise ValueError("invalid Z3 object list")
        return count == "1"


def package(entry, license_file, archive):
    if not cm.cache_entry_intact(entry):
        raise ValueError("incomplete Z3 build")
    files = [entry / "KEY", entry / "libz3.a.sha256", entry / "lib/libz3.a",
             *sorted((entry / "include").glob("*.h"))]
    if not (entry / "include/z3.h").is_file():
        raise ValueError("missing Z3 headers")
    with zipfile.ZipFile(archive, "x", zipfile.ZIP_DEFLATED, compresslevel=1) as bundle:
        bundle.write(license_file, "LICENSE.txt")
        for file in files:
            bundle.write(file, file.relative_to(entry))
    return cm.file_digest(archive)


def install(archive, checksum, cache):
    if cm.file_digest(archive) != checksum:
        raise ValueError("Z3 archive checksum mismatch")
    cache.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache) as temp, zipfile.ZipFile(archive) as bundle:
        names = bundle.namelist()
        required = {"LICENSE.txt", "KEY", "libz3.a.sha256", "lib/libz3.a", "include/z3.h"}
        if (not required.issubset(names) or len(set(names)) != len(names)
                or sum(item.file_size for item in bundle.infolist()) > LIMIT
                or any(stat.S_ISLNK(item.external_attr >> 16) for item in bundle.infolist())
                or any(n not in required and not re.fullmatch(r"include/[a-zA-Z0-9_+.-]+\.h", n)
                       for n in names)):
            raise ValueError("unexpected Z3 archive layout")
        key = hashlib.sha256(bundle.read("KEY")).hexdigest()
        entry = Path(temp) / key
        for name in names:
            path = entry / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with bundle.open(name) as src, path.open("xb") as dst:
                shutil.copyfileobj(src, dst)
        if not cm.cache_entry_intact(entry):
            raise ValueError("invalid static library")
        target = cache / key
        entry.rename(target)
        cm.read_only(target)
    print(f"Z3 verified {key}. CMake will check compatibility.")


def pack(source, profile, cache):
    folder = Path(os.environ["Z3_GATE_FOLDER"])
    if profile != "release" or not re.fullmatch("target/release/build/z3-sys-[a-zA-Z0-9]+", str(folder)):
        raise ValueError("expected a release Z3 build")
    recorded, prefix, defines, key = cm.recorded_install(folder)
    if (recorded.resolve() != source.resolve() or prefix.resolve() != (folder / "out").absolute()
            or "-DCMAKE_BUILD_TYPE=Release" not in defines):
        raise ValueError("wrong Z3 handoff source, install directory or profile")
    entry = cache.resolve() / hashlib.sha256(key.encode()).hexdigest()
    for root in (prefix.resolve(), entry):
        files = [root / "lib/libz3.a", *sorted((root / "include").glob("*.h"))]
        if any(not f.is_file() or f.resolve() != f for f in files):
            raise ValueError("expected regular Z3 files without links")
    if (not cm.cache_entry_intact(entry)
            or cm.file_digest(prefix / "lib/libz3.a") != cm.file_digest(entry / "lib/libz3.a")):
        raise ValueError("saved Z3 does not match the release build")
    package(entry, source.parent / "z3/LICENSE.txt", Path(os.environ["Z3_GATE_FILE"]))
    return "Prepared the release library for the hooks job in this run."


def unpack(source, profile, cache):
    if profile != "release":
        raise ValueError("expected a release Z3 archive")
    install(Path(os.environ["Z3_GATE_FILE"]), os.environ["Z3_GATE_DIGEST"], cache)
    return "Verified the release library from this run. CMake will check compatibility."


def download(name, checksum, cache, *, public=False):
    with tempfile.TemporaryDirectory() as temp:
        archive = Path(temp) / "z3.zip"
        if public:
            if not isinstance(checksum, str) or not re.fullmatch(r"[0-9a-f]{64}", checksum):
                raise ValueError("invalid Z3 pin")
            cmd = ["curl", "-q", "--proto", "=https", "--proto-redir", "=https",
                   "--fail", "--silent", "--show-error", "--connect-timeout", "5",
                   "--retry", "2", "--retry-connrefused", "--retry-max-time", "15",
                   "--max-time", "90", "--max-filesize", str(LIMIT), "--output", str(archive),
                   f"https://z3.talia.run/{checksum}.zip"]
            result = subprocess.run(cmd, stdin=subprocess.DEVNULL)
            if result.returncode:
                raise ValueError(f"public transfer failed (curl {result.returncode})")
        else:
            transfer(name, checksum, archive)
        install(archive, checksum, cache)


def preflight(source, profile, cache, lookup=None):
    name = identity(source, profile, lookup)
    pins = json.loads(PINS.read_text())
    if os.environ["REBUILD"] == "true":
        return "Explicit source rebuild. Skipping cache reuse."
    if os.environ["REBUILD"] != "false" or not isinstance(pins, dict):
        raise ValueError("invalid publisher inputs")
    if name in pins:
        download(name, pins[name], cache)
        return "Verified reviewed archive. Cargo will test its full CMake key."
    if pending(name):
        raise ValueError("An archive already exists for this identity. Review the pin or request a rebuild.")
    return "No published archive. Building from source."


def restore(source, profile, cache, lookup=None, *, public=False):
    if lookup is None:
        lookup = {}
    try:
        name = identity(source, profile, lookup)
        pins = json.loads(PINS.read_text())
        if not isinstance(pins, dict):
            raise ValueError("invalid pin file")
        if name not in pins:
            prefix = name.rpartition("/")[0] + "/"
            same = sorted(k for k in pins if k.startswith(prefix) and re.fullmatch(
                "[a-f0-9]{64}", k[len(prefix):]))
            reason = ("Identity mismatch. Reviewed " + ", ".join(f"`{k}`" for k in same)
                      if same else "No reviewed identity for this platform and profile")
            lookup["status"] = "mismatch" if same else "unreviewed"
            return f"No Z3 pin for `{name}`. {reason}. Building from source."
        checksum = pins[name]
        download(name, checksum, cache, public=public)
        lookup.update(status="verified", checksum=checksum)
        if public:
            lookup["origin"] = "public"
            return f"Verified public R2 download `{checksum}`. CMake still checks compatibility."
        return f"Verified download `{checksum}`. CMake still checks compatibility."
    except (OSError, ValueError, KeyError, subprocess.SubprocessError, zipfile.BadZipFile) as e:
        reason = error_reason(e)
        lookup["status"] = "failed"
        if reason.startswith("missing or invalid R2 credentials"):
            lookup.update(status="credentials", fields=invalid_fields())
        elif reason == "Z3 archive checksum mismatch":
            lookup["status"] = "checksum"
        elif match := re.fullmatch(r"(?:public|private) transfer failed \((HTTP [1-5][0-9]{2}|curl [0-9]{1,3})\)", reason):
            lookup["transfer"] = match[1]
        print(f"Z3 unavailable ({reason}). Building from source.", file=sys.stderr)
        if os.environ.get("GITHUB_ACTIONS") == "true":
            print("::warning::Z3 restore failed. Check the restore log for the source build fallback.")
        return f"Restore failed ({reason}). Building from source."


def publish(source, profile, cache):
    name = identity(source, profile)
    entries = [d for d in cache.iterdir() if cm.cache_entry_intact(d)]
    if len(entries) != 1:
        raise ValueError("expected one freshly built Z3")
    entry = entries[0]
    if f"-DCMAKE_BUILD_TYPE={profile.title()}" not in (entry / "KEY").read_text().splitlines():
        raise ValueError("wrong Z3 build profile")
    with tempfile.TemporaryDirectory() as temp:
        archive = Path(temp) / "z3.zip"
        checksum = package(entry, source.parent / "z3/LICENSE.txt", archive)
        install(archive, checksum, Path(temp) / "verify")
        archive_size = archive.stat().st_size
        transfer(name, checksum, archive, upload=True)
        downloaded = Path(temp) / "download.zip"
        transfer(name, checksum, downloaded)
        if cm.file_digest(downloaded) != checksum:
            raise ValueError("uploaded Z3 archive did not round trip")
    print("Review this pin before adding it to scripts/z3/z3-pins.json")
    pin = json.dumps({name: checksum})
    print(pin)
    return (f"Uploaded and verified {archive_size / 2**20:.2f} MiB. Review the pin."
            f"\n\n<details>\n<summary>Proposed pin</summary>\n\n```json\n{pin}\n```\n\n</details>")


if __name__ == "__main__":
    op, profile = sys.argv[1:]
    public = op == "restore-public"
    if public:
        op = "restore"
    lookup = {}
    options = {"lookup": lookup} if op in ("restore", "preflight") else {}
    if public:
        options["public"] = True
    try:
        result = {"restore": restore, "publish": publish, "preflight": preflight, "pack": pack, "unpack": unpack}[op](
            Path("vendor/z3-build"), profile, Path(os.environ["TALIA_PREBUILT_Z3_DIR"]), **options)
    except (OSError, ValueError, KeyError, XML.ParseError, zipfile.BadZipFile) as error:
        reason = error_reason(error)
        raise SystemExit(f"Z3 {op} failed ({reason})") from None
    if op != "publish":
        print(result)
        if options and os.environ.get("GITHUB_ENV"):
            try:
                with open(os.environ["GITHUB_ENV"], "a", encoding="utf-8") as env:
                    print("TALIA_Z3_LOOKUP=" + json.dumps(lookup), file=env)
            except OSError:
                print("Could not record Z3 lookup details for the summary.", file=sys.stderr)
    elif os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            print(f"**Z3 {op} / {profile}** {result}", file=summary)
