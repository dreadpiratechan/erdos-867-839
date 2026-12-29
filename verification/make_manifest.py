"""Generate or verify MANIFEST.sha256 for the standalone release repository.

Excludes build caches, VCS metadata, temporary files, and the manifest itself.
Usage:
  python verification/make_manifest.py          # write MANIFEST.sha256
  python verification/make_manifest.py --check  # verify against MANIFEST.sha256
"""
from __future__ import annotations

import argparse
import hashlib
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "MANIFEST.sha256"

EXCLUDE_DIRS = {".git", ".lake", "target", "__pycache__", ".pytest_cache"}
EXCLUDE_FILES = {"MANIFEST.sha256"}
EXCLUDE_SUFFIXES = {".pyc", ".pyo", ".aux", ".log.tmp", ".toc", ".out", ".bbl", ".blg", ".fls", ".fdb_latexmk"}


def iter_release_files(skip_logs: bool = False) -> list[pathlib.Path]:
    out = []
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT)
        if any(part in EXCLUDE_DIRS for part in rel.parts):
            continue
        if skip_logs and len(rel.parts) >= 2 and rel.parts[0] == "verification" and rel.parts[1] == "logs":
            continue
        if rel.as_posix() in EXCLUDE_FILES:
            continue
        if p.suffix in EXCLUDE_SUFFIXES:
            continue
        out.append(p)
    out.sort(key=lambda x: x.relative_to(ROOT).as_posix())
    return out


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--skip-logs", action="store_true", help="Exclude verification/logs/ during check")
    args = ap.parse_args()

    if not args.check:
        files = iter_release_files(skip_logs=False)
        lines = [f"{sha256_file(p)}  {p.relative_to(ROOT).as_posix()}" for p in files]
        MANIFEST.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
        print(f"Wrote {MANIFEST.name}: {len(lines)} files listed.")
        return 0

    if not MANIFEST.exists():
        print(f"ERROR: {MANIFEST} not found")
        return 1
    expected: dict[str, str] = {}
    for line in MANIFEST.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.split("  ", 1)
        if args.skip_logs and rel.startswith("verification/logs/"):
            continue
        expected[rel] = digest

    actual_files = {p.relative_to(ROOT).as_posix(): p for p in iter_release_files(skip_logs=args.skip_logs)}
    missing = sorted(set(expected) - set(actual_files))
    unlisted = sorted(set(actual_files) - set(expected))
    changed = []
    for rel, exp_d in sorted(expected.items()):
        if rel in actual_files:
            act_d = sha256_file(actual_files[rel])
            if act_d != exp_d:
                changed.append(rel)

    print(f"MANIFEST CHECK: {len(expected)} listed, {len(missing)} missing, {len(changed)} changed, {len(unlisted)} unlisted.")
    if missing:
        print("  MISSING:", missing[:10])
    if changed:
        print("  CHANGED:", changed[:10])
    if unlisted:
        print("  UNLISTED:", unlisted[:10])
    if missing or changed or unlisted:
        return 1
    print("MANIFEST CHECK PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
