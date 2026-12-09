#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

lake build

# Scan Lean sources for forbidden placeholders/declarations, ignoring
# comments and docstrings (many module headers say "sorry-free").
python3 - <<'PYEOF'
import pathlib, re, sys

def strip_comments(src: str) -> str:
    """Blank out Lean line comments and (nested) block comments, keeping
    newlines so line numbers stay correct. String literals are preserved."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        c, nxt = src[i], src[i + 1] if i + 1 < n else ""
        if depth:
            if c == "/" and nxt == "-":
                depth += 1; i += 2; continue
            if c == "-" and nxt == "/":
                depth -= 1; i += 2; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if c == "/" and nxt == "-":
            depth = 1; i += 2; continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1; continue
        out.append(c); i += 1
    return "".join(out)

checks = [
    ("forbidden placeholder: sorry", re.compile(r"\bsorry\b")),
    ("forbidden placeholder: admit", re.compile(r"\badmit\b")),
    ("forbidden declaration: axiom/constant", re.compile(r"^\s*(axiom|constant)\b")),
]
found = False
for p in sorted(pathlib.Path(".").rglob("*.lean")):
    if ".lake" in p.parts:
        continue
    lines = strip_comments(p.read_text(encoding="utf-8")).splitlines()
    for no, line in enumerate(lines, 1):
        for what, rx in checks:
            if rx.search(line):
                print(f"{p}:{no}: {what}: {line.strip()}")
                found = True
sys.exit(1 if found else 0)
PYEOF

echo "OK"
