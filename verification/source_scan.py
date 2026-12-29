"""Static comment-stripped scan of all Lean proof modules in `lean/` for forbidden constructs."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean" if (ROOT / "lean").exists() else ROOT
PROOF_DIR = LEAN_DIR / "Erdos" / "Proofs"
ROOT_MODS = [
    LEAN_DIR / "Erdos867839v4.lean",
    LEAN_DIR / "Erdos867839v5.lean",
    LEAN_DIR / "Erdos867839v6.lean",
]

PATTERNS = [
    ("sorry", r"\bsorry\b"),
    ("admit", r"\badmit\b"),
    ("axiom", r"\baxiom\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("decide_native", r"\bdecide\s*\+\s*native\b"),
    ("implemented_by", r"\bimplemented_by\b"),
    ("unsafe", r"\bunsafe\b"),
    ("partial", r"\bpartial\b"),
    ("extern", r"\bextern\b"),
    ("opaque", r"\bopaque\b"),
    ("set_option", r"\bset_option\b"),
    ("macro_rules", r"\bmacro_rules\b"),
    ("run_meta", r"\brun_meta\b"),
    ("local_elab", r"\belab\b"),
]


def strip_lean_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def main():
    files = sorted(PROOF_DIR.glob("*.lean"))
    for rm in ROOT_MODS:
        if rm.exists():
            files.append(rm)
    if len(files) < 7:
        print(f"ERROR: expected at least 7 Lean files, found {len(files)}")
        return 1
    hits = []
    total_lines = 0
    for f in files:
        raw = f.read_text(encoding="utf-8")
        total_lines += len(raw.splitlines())
        stripped = strip_lean_comments(raw)
        for name, pat in PATTERNS:
            for m in re.finditer(pat, stripped):
                line_no = stripped[:m.start()].count("\n") + 1
                hits.append((f.name, line_no, name, m.group(0)))
    print(f"Scanned {len(files)} files ({total_lines} lines, comments stripped).")
    if hits:
        print("HITS FOUND:")
        for h in hits:
            print(" ", h)
        return 1
    print("SOURCE SCAN PASSED: 0 forbidden constructs found.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
