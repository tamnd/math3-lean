"""Find a full name that two modules declare.

Lake builds each module alone, so it does not see that two modules of one volume have the same name. Only a module that imports both fails, with "environment already contains". This check reads the text, so it needs no build.
Usage: python3 scripts/dupnames.py [FOLDER ...]
It reads each .lean file under the folders (`Math3` if there is none). Exit code 1 means that a name is there twice. It skips private names and instances without a name.
"""
import pathlib
import re
import sys

NAME = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)"
FULL = rf"{NAME}(?:\.(?:{NAME}|\d+))*"
MODIFIERS = r"(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*"
KINDS = r"(?:theorem|lemma|def|abbrev|structure|inductive|class\s+inductive|class|opaque|axiom|irreducible_def|instance)"
DECLARATION = re.compile(rf"({MODIFIERS}){KINDS}\s+(?:\(priority[^)]*\)\s*)?({FULL})")
SCOPE = re.compile(rf"(?:(?:noncomputable|public|meta)\s+)*(namespace|section|mutual|end)\b[ \t]*({FULL})?")
TOKEN = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\[^\n]|[^\'\\\n])\'', re.S)


def blank(text):
    """The text with a space for each character of a comment or a string. Line ends stay."""
    out, pos, depth, start = [], 0, 0, 0
    hide = lambda s: re.sub(r"[^\n]", " ", s)
    while m := (re.compile(r"/-|-/") if depth else TOKEN).search(text, pos):
        t = m[0]
        if depth:
            depth += 1 if t == "/-" else -1
            if depth == 0:
                out.append(hide(text[start:m.end()]))
        else:
            out.append(text[pos:m.start()])
            if t == "/-":
                depth, start = 1, m.start()
            elif t[0] == "'" and m.start() and re.match(r"[\w']", text[m.start() - 1]):
                out.append(t[0])  # a prime at the end of a name, not a character
                pos = m.start() + 1
                continue
            else:
                out.append(hide(t))
        pos = m.end()
    out.append(hide(text[start:]) if depth else text[pos:])
    return "".join(out)


def without_attributes(text):
    """The text with spaces for each `@[...]`, so that a declaration starts its line."""
    out, pos = [], 0
    while (i := text.find("@[", pos)) >= 0:
        j, depth = i + 2, 1
        while j < len(text) and depth:
            depth += {"[": 1, "]": -1}.get(text[j], 0)
            j += 1
        out += [text[pos:i], re.sub(r"[^\n]", " ", text[i:j])]
        pos = j
    return "".join(out) + text[pos:]


def names(path):
    """Pairs (line, full name) of the declarations of a file."""
    stack = []
    for number, line in enumerate(without_attributes(blank(path.read_text(encoding="utf-8"))).split("\n"), 1):
        line = re.sub(r"^\s*(?:open\b.*?\bin\s+)?", "", line)
        if m := SCOPE.match(line):
            word, name = m[1], m[2] or ""
            if word != "end":
                stack.append((word, name))
            elif not stack or stack[-1][1] != name:
                raise ValueError(f"{path}:{number}: `end {name}` does not close {stack[-1:]}")
            else:
                stack.pop()
        elif m := DECLARATION.match(line):
            if "private" in m[1].split():
                continue
            full = m[2]
            if full.startswith("_root_."):
                full = full[7:]
            else:
                full = ".".join([n for w, n in stack if w == "namespace"] + [full])
            yield number, full


def main(folders):
    seen, files, faults = {}, 0, 0
    for folder in folders:
        for path in sorted(pathlib.Path(folder).rglob("*.lean")):
            files += 1
            for number, name in names(path):
                if name in seen and seen[name][0] != path:
                    faults += 1
                    print(f"{path}:{number}: {name} is also in {seen[name][0]}:{seen[name][1]}")
                else:
                    seen.setdefault(name, (path, number))
    print(f"dupnames: {files} files, {len(seen)} names, {faults} problem(s)")
    return 1 if faults or not files else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:] or ["Math3"]))
