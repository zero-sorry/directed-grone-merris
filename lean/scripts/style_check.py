#!/usr/bin/env python3
"""Source-level hygiene and style audit for the DirectedGroneMerris Lean library.

Checks every `.lean` file of the library (the root module and `DirectedGroneMerris/`):

  * no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`,
    `set_option`, `nolint`, `#exit`, `#eval`, `#print`, or bare `import Mathlib`;
  * at most 10,000 code lines per file;
  * at most 200 code lines per declaration (statement plus proof).

Comments, docstrings and blank lines are not code lines. The scan works on the source text with
comments and string literals removed, so a forbidden word inside a docstring is not reported.
Exit status 0 means every check passed. Standard library only.
"""
from __future__ import annotations

import pathlib
import re
import sys

MAX_FILE_CODE_LINES = 10_000
MAX_DECL_CODE_LINES = 200

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom declaration", re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?axiom\b", re.M)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[\s*extern\b")),
    ("set_option", re.compile(r"\bset_option\b")),
    ("nolint", re.compile(r"\bnolint\b")),
    ("#exit", re.compile(r"#exit\b")),
    ("#eval", re.compile(r"#eval\b")),
    ("#print", re.compile(r"#print\b")),
    ("bare `import Mathlib`", re.compile(r"^\s*(?:public\s+)?import\s+Mathlib\s*$", re.M)),
]

DECL_START = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|example|opaque)\b"
)
BOUNDARY = re.compile(r"^(?:end\b|namespace\b|section\b|open\b|variable\b|universe\b|@\[expose\]|public\s+section\b)")


def strip_comments(text: str) -> str:
    """Remove nested block comments, line comments and string literals; keep line breaks."""
    out = []
    i, n, depth = 0, len(text), 0
    in_str = False
    while i < n:
        c = text[i]
        two = text[i:i + 2]
        if depth == 0 and in_str:
            if c == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if c == '"':
                in_str = False
            out.append("\n" if c == "\n" else " ")
            i += 1
            continue
        if two == "/-":
            depth += 1
            out.append("  ")
            i += 2
            continue
        if depth > 0:
            if two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if c == "\n" else " ")
            i += 1
            continue
        if two == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        if c == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


def audit_file(path: pathlib.Path, rel: str) -> tuple[list[str], int, int, str]:
    problems: list[str] = []
    code = strip_comments(path.read_text(encoding="utf-8"))
    lines = code.splitlines()
    for label, pat in FORBIDDEN:
        for m in pat.finditer(code):
            line_no = code[: m.start()].count("\n") + 1
            problems.append(f"{rel}:{line_no}: forbidden {label}")
    code_lines = sum(1 for ln in lines if ln.strip())
    if code_lines > MAX_FILE_CODE_LINES:
        problems.append(f"{rel}: {code_lines} code lines > {MAX_FILE_CODE_LINES}")

    longest, longest_name = 0, ""
    cur_name, cur_count = None, 0

    def close() -> None:
        nonlocal longest, longest_name
        if cur_name is None:
            return
        if cur_count > MAX_DECL_CODE_LINES:
            problems.append(f"{rel}: declaration `{cur_name}` has {cur_count} code lines > {MAX_DECL_CODE_LINES}")
        if cur_count > longest:
            longest, longest_name = cur_count, cur_name

    for ln in lines:
        if not ln.strip():
            continue
        if DECL_START.match(ln):
            close()
            toks = re.sub(r"^@\[[^\]]*\]\s*", "", ln).split()
            kw_idx = next(i for i, t in enumerate(toks) if t in {
                "theorem", "lemma", "def", "abbrev", "instance", "structure", "class",
                "inductive", "example", "opaque"})
            cur_name = toks[kw_idx + 1] if kw_idx + 1 < len(toks) else toks[kw_idx]
            cur_count = 1
        elif BOUNDARY.match(ln):
            close()
            cur_name, cur_count = None, 0
        elif cur_name is not None:
            cur_count += 1
    close()
    return problems, code_lines, longest, longest_name


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    files = [root / "DirectedGroneMerris.lean"] + sorted((root / "DirectedGroneMerris").glob("*.lean"))
    all_problems: list[str] = []
    total = 0
    for f in files:
        rel = f.relative_to(root).as_posix()
        problems, code_lines, longest, longest_name = audit_file(f, rel)
        total += code_lines
        all_problems += problems
        print(f"  {rel}: {code_lines} code lines; longest declaration `{longest_name}` ({longest} lines)")
    print(f"  {len(files)} files, {total} code lines")
    for p in all_problems:
        print("STYLE VIOLATION:", p)
    if all_problems:
        return 1
    print("style audit: 0 violations")
    return 0


if __name__ == "__main__":
    sys.exit(main())
