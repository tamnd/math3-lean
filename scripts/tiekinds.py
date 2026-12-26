"""Find a tie whose declaration has the wrong kind for its label.

The prefix of a label gives the kind of the block in the handbook: `def:` is a definition, `thm:`, `prop:`, `lem:` and `cor:` are statements, `alg:` is an algorithm, `exr:` is an exercise. The handbook refuses a theorem under a definition, and data under a theorem (its rule L002).
Usage: python3 scripts/tiekinds.py [PATH ...]
A folder (`Math3` if there is none): it reads the text of each .lean file, so it needs no build. Where the text does not show the kind, it says nothing. A .json file: it reads the kinds that Lean gives in `book.json`, and that check is complete.
Exit code 1 means that there is a problem.
"""
import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
from dupnames import KINDS, MODIFIERS, blank, without_attributes  # noqa: E402

STATEMENT = {"theorem", "statement"}
DEFINITION = {"definition", "inductive", "structure", "instance", "opaque", "statement"}
# The same table as in the rule L002 of the handbook tool.
ALLOWED = {
    "def": DEFINITION,
    "thm": STATEMENT,
    "prop": STATEMENT,
    "lem": STATEMENT,
    "cor": STATEMENT,
    "alg": {"definition", "inductive", "structure", "opaque", "theorem", "statement"},
    "exr": {"exercise", "solution"},
}
TIE = re.compile(r'@\[[^\]\n]*\bbook "([^"\n]+)"')
START = re.compile(rf"\s*{MODIFIERS}({KINDS})\b")
OPEN, CLOSE = "([{⦃⟨", ")]}⦄⟩"


def body(text):
    """The place of the first `:=`, `|` or `where` outside brackets, and the type before it."""
    depth, colon = 0, None
    for m in re.finditer(r":=|\bwhere\b|\n\n|[()\[\]{}⦃⦄⟨⟩:|]", text):
        t = m[0]
        if t in OPEN:
            depth += 1
        elif t in CLOSE:
            depth -= 1
        elif depth == 0 and t == ":" and colon is None:
            colon = m.end()
        elif depth == 0 and t != ":":
            return None if colon is None else text[colon:m.start()]
    return None if colon is None else text[colon:]


def kind(text):
    """The kind of the declaration at the start of `text`, or "" where the text does not show it."""
    m = START.match(text)
    if not m:
        return ""
    word = m[1].split()[0]
    if word in ("theorem", "lemma"):
        return "theorem"
    if word in ("structure", "inductive", "opaque"):
        return word
    if word == "class":
        return "structure"
    if word in ("def", "abbrev", "irreducible_def"):
        of = body(text[m.end():])
        if of is None:
            return ""
        return "statement" if re.search(r"\bProp\s*$", of) else "definition"
    return ""  # an instance can be a proof or data


def ties(path):
    """The ties of a file or of a book: place, label, name and kind."""
    if path.suffix == ".json":
        for d in json.loads(path.read_text(encoding="utf-8"))["decls"]:
            if d.get("label") and not d.get("deprecated"):
                yield f"{path}: {d['name']}", d["label"], d["kind"]
        return
    text = path.read_text(encoding="utf-8")
    plain = without_attributes(blank(text))
    for m in TIE.finditer(text):
        k = kind(plain[m.end():])
        if m[1].startswith("exr:"):
            continue  # Lean gives the kinds of the exercises by their library
        if k:
            yield f"{path}:{text.count(chr(10), 0, m.start()) + 1}", m[1], k


def main(paths):
    count = faults = 0
    for root in map(pathlib.Path, paths):
        for path in sorted(root.rglob("*.lean")) if root.is_dir() else [root]:
            for place, label, k in ties(path):
                count += 1
                allowed = ALLOWED.get(label.split(":")[0])
                if allowed is None:
                    faults += 1
                    print(f"{place}: the label {label} has no kind that a tie can have")
                elif k not in allowed:
                    faults += 1
                    print(f"{place}: {label} cannot have a declaration of the kind {k}")
    print(f"tiekinds: {count} ties, {faults} problem(s)")
    return 1 if faults or not count else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:] or ["Math3"]))
