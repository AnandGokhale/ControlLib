#!/usr/bin/env python3
"""Generate the search index, the textbook pages and the topic pages of the home page.

Usage (from anywhere):  python3 scripts/build_site_index.py

Reads the Lean sources and blueprint/src/content.tex as text (it does not run Lean) and writes,
under home_page/:

* assets/search-index.json  one row per public declaration.  With a `@[blueprint "label" ...]`
                            node: its title, its statement as HTML with the mathematics left in
                            TeX, its reference, and where it is in the Lean docs and in the
                            blueprint.  Without one: its docstring as the statement;
* textbooks/                a page per textbook, from the `Reference:` lines of the docstrings;
* topics/                   a page per chapter of the blueprint: the Lean files behind each of
                            its sections, with their module docstrings.

All three are generated on every site build and are not committed.
"""

import json
import re
import shutil
import sys
import unicodedata
from collections import defaultdict
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "ControlLib"
SITE = ROOT / "home_page"
INDEX = SITE / "assets" / "search-index.json"
TEXTBOOKS = SITE / "textbooks"
TOPICS = SITE / "topics"
CONTENT = ROOT / "blueprint" / "src" / "content.tex"
MACROS = ROOT / "blueprint" / "src" / "macros" / "common.tex"
# The books that get a page listing their results by item number.  A page reproduces the order of
# a whole book, so a book is listed here only with its authors' permission.  Results that cite any
# other source still show the citation on the result itself.
BOOK_PAGES = {"bullo-contraction-theory", "pappas-linear-systems"}

KINDS = ("theorem", "lemma", "def", "abbrev", "structure", "class", "instance", "inductive")
MODIFIERS = ("private", "protected", "noncomputable", "nonrec", "public", "unsafe", "partial")
ENVS = {"thm": "theorem", "lem": "lemma", "def": "definition", "cor": "corollary",
        "prop": "proposition"}
KIND_ENV = {"def": "definition", "abbrev": "definition", "structure": "definition",
            "class": "definition", "inductive": "definition", "instance": "definition"}


# ---------------------------------------------------------------------------------------------
# Lean source
# ---------------------------------------------------------------------------------------------

OPENER = re.compile(r'/-|--|"')
COMMENT_EDGE = re.compile(r"/-|-/")
STRING_END = re.compile(r'(?:[^"\\]|\\.)*"?', re.S)
BLANK = re.compile(r"[^\n]")


def mask(src):
    """`src` with comments, docstrings and string literals blanked out, same length and lines."""
    out, i = [], 0
    while True:
        m = OPENER.search(src, i)
        if not m:
            out.append(src[i:])
            return "".join(out)
        start = m.start()
        if m.group() == "/-":          # block comment or docstring; they nest
            depth, j = 1, m.end()
            while depth:
                edge = COMMENT_EDGE.search(src, j)
                if not edge:
                    j = len(src)
                    break
                depth += 1 if edge.group() == "/-" else -1
                j = edge.end()
        elif m.group() == "--":        # line comment
            j = src.find("\n", start)
            j = len(src) if j < 0 else j
        else:                          # string literal: keep the quotes
            start += 1
            j = STRING_END.match(src, start).end()
            out.append(src[i:start])
            out.append(BLANK.sub(" ", src[start:j - 1]) + src[j - 1:j])
            i = j
            continue
        out.append(src[i:start])
        out.append(BLANK.sub(" ", src[start:j]))
        i = j


def namespaces(code):
    """For each line of the masked source, the namespace open at that line; and what went wrong."""
    stack, result, wrong = [], [], []
    for k, line in enumerate(code.split("\n")):
        result.append(".".join(name for kind, name in stack if kind == "ns"))
        ns = re.match(r"namespace\s+(\S+)", line)
        sec = re.match(r"(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable|meta)\s+)*"
                       r"section\b[ \t]*(\S*)", line)
        end = re.match(r"end\b[ \t]*(\S*)", line)
        if ns:
            stack.append(("ns", ns.group(1)))
        elif sec:
            stack.append(("sec", sec.group(1)))
        elif end:
            if not stack or stack.pop()[1] != end.group(1):
                wrong.append(f"line {k + 1}: `{line.strip()}` closes nothing or another scope")
    return result, wrong  # scopes still open at the end of the file are closed by Lean


BRACKET = re.compile(r"[\[\]]")


def attribute_end(code, start):
    """Index just after the `]` closing the attribute that opens at `code[start:start+2] == '@['`."""
    depth, i = 1, start + 2
    while depth:
        m = BRACKET.search(code, i)
        if not m:
            return len(code)
        depth += 1 if m.group() == "[" else -1
        i = m.end()
    return i


def lean_string(s):
    """The value of a Lean string literal's body."""
    return re.sub(r"\\(.)", lambda m: {"n": "\n", "t": "\t"}.get(m.group(1), m.group(1)), s)


def field(attr, name):
    """The docstring-valued field `(name := /-- ... -/)` of a blueprint attribute."""
    m = re.search(r"\(%s\s*:=\s*/--(.*?)-/\s*\)" % name, attr, re.S)
    return m.group(1) if m else ""


def string_field(attr, name):
    m = re.search(r'\(%s\s*:=\s*"((?:[^"\\]|\\.)*)"\s*\)' % name, attr, re.S)
    return lean_string(m.group(1)) if m else ""


REFERENCE = re.compile(r"^([^*;]+?), \*([^*]+)\* \(([^()]+)\), (.+)$")
SPACE = re.compile(r"\s*")
WORD = re.compile(r"[A-Za-z_]+")
DECLARATION = re.compile(r"(%s)\b[ \t]*([^\s(:{\[]*)" % "|".join(KINDS))
# A declaration at the start of a line, after attributes that fit on that line: its modifiers,
# keyword and name.  Instances are left out: they are found by class, not by name.
LINE_DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*((?:(?:%s)\s+)*)(%s)\b[ \t]*([^\s(:{\[]*)"
    % ("|".join(MODIFIERS), "|".join(k for k in KINDS if k != "instance")), re.M)


def split_references(doc):
    """The docstring without its `Reference:` lines, and those references.

    A reference in the standard form `<Author>, *<Title>* (<edition>), <item>.` becomes
    `author`, `title`, `edition`, `item`; any other one is kept as `text`.  One line may give a
    second one after `; `.  Sentences after the item (a note on the differences from the book)
    go back to the docstring.
    """
    parts = re.split(r"(?:^|\s)References?:\s", doc)
    doc, refs = parts[0].strip(), []
    for part in parts[1:]:
        m = REFERENCE.match(part.strip())
        if not m:
            refs.append(dict(text=part.strip().rstrip(".")))
            continue
        item, note = (re.split(r"\.\s+(?=[A-Z])", m.group(4), maxsplit=1) + [""])[:2]
        ref = dict(author=m.group(1), title=m.group(2), edition=m.group(3), item=item.rstrip("."))
        refs.append(ref)
        head, _, tail = ref["item"].partition("; ")
        second = REFERENCE.match(tail)
        if second:
            ref["item"] = head
            refs.append(dict(author=second.group(1), title=second.group(2),
                             edition=second.group(3), item=second.group(4)))
        doc = (doc + " " + note).strip()
    return doc, refs


def docstring_before(src, j, attributes):
    """The docstring that ends just before position `j`, attributes in between skipped."""
    for attr_start, attr_end in reversed(attributes):
        if attr_end > j:
            continue
        if src[attr_end:j].strip():
            break
        j = attr_start
    close = src.rfind("-/", 0, j)
    if close < 0 or src[close + 2:j].strip():
        return ""
    opening = src.rfind("/--", 0, close)
    doc = src[opening + 3:close] if opening >= 0 else ""
    return "" if "-/" in doc else doc  # the comment that ends here is not a docstring


def full_name(namespace, short):
    if short.startswith("_root_."):
        return short[len("_root_."):]
    return f"{namespace}.{short}" if namespace else short


def parse_file(path, problems):
    """The public declarations of one Lean file: those with a blueprint node, then the others."""
    src = path.read_text(encoding="utf-8")
    rel = path.relative_to(ROOT).as_posix()
    code = mask(src)
    ns_at, wrong = namespaces(code)
    problems += [f"{rel}: {w}" for w in wrong]
    line_of = lambda pos: src.count("\n", 0, pos) + 1
    rows, attributes, with_node = [], [], set()
    for m in re.finditer(r"@\[", code):
        start, end = m.start(), attribute_end(code, m.start())
        attributes.append((start, end))
        b = re.search(r"\bblueprint\s*\"", code[start:end])
        if not b:
            continue
        attr = src[start:end]
        label = re.match(r'blueprint\s*"([^"]*)"', attr[b.start():]).group(1)
        where = f"{rel}:{line_of(start)} ({label})"

        # After the attribute: more attributes, modifiers, then the keyword and the name.
        i, modifiers = end, []
        while True:
            i = SPACE.match(code, i).end()
            if code.startswith("@[", i):
                i = attribute_end(code, i)
                continue
            word = WORD.match(code, i)
            if word and word.group(0) in MODIFIERS:
                modifiers.append(word.group(0))
                i = word.end()
                continue
            break
        d = DECLARATION.match(code, i)
        if not d:
            problems.append(f"{where}: no declaration after the attribute")
            continue
        kind, short = d.group(1), src[d.start(2):d.end(2)]
        with_node.add(d.start())
        if "private" in modifiers:
            continue
        if not short:
            problems.append(f"{where}: {kind} without a name")
            continue
        name = full_name(ns_at[line_of(i) - 1], short)

        # Before the attribute: other attributes, then the docstring.
        doc = docstring_before(src, start, attributes[:-1])
        if not doc:
            problems.append(f"{where}: no docstring")
        doc, refs = split_references(" ".join(doc.split()))

        title = string_field(attr, "title")
        if not title:
            problems.append(f"{where}: no title")
        env = string_field(attr, "latexEnv")
        if not env:
            prefixes = [ENVS[p] for p in label.split(":")[:-1] if p in ENVS]
            env = prefixes[-1] if prefixes else KIND_ENV.get(kind, kind)
        rows.append(dict(name=name, kind=kind, env=env, file=rel, line=line_of(i), label=label,
                         title=tex_to_text(title), doc=doc,
                         statement=field(attr, "statement"), refs=refs))

    # The public declarations without a node.  They have no label and no title; `docstring` is
    # what the search shows for them.  A theorem is listed as a lemma: without a node nothing
    # says it is a main result.
    for m in LINE_DECLARATION.finditer(code):
        short = src[m.start(3):m.end(3)]
        if m.start(2) in with_node or "private" in m.group(1).split() or not short:
            continue
        kind, line = m.group(2), line_of(m.start(2))
        rows.append(dict(name=full_name(ns_at[line - 1], short), kind=kind,
                         env=KIND_ENV.get(kind, "lemma"), file=rel, line=line,
                         docstring=docstring_before(src, m.start(), attributes).strip()))
    return rows


def module_doc(path):
    """Title and body (Markdown, without the title line) of a file's module docstring."""
    src = path.read_text(encoding="utf-8")
    m = re.search(r"/-!(.*?)-/", src, re.S)
    if not m:
        return "", ""
    text = m.group(1).strip("\n")
    t = re.match(r"\s*#\s+(.*)\n?", text)
    if not t:
        return "", text
    return t.group(1).strip(), text[t.end():].strip("\n")


# ---------------------------------------------------------------------------------------------
# Text
# ---------------------------------------------------------------------------------------------

ACCENTS = {'"': "\u0308", "'": "\u0301", "`": "\u0300", "^": "\u0302", "~": "\u0303",
           "v": "\u030c", "c": "\u0327", "H": "\u030b", "=": "\u0304", ".": "\u0307"}
KEEP_ARGUMENT = ("emph", "textbf", "textit", "textup", "textrm", "textsf", "texttt", "text",
                 "mathrm", "mathbf", "mathcal", "mathbb", "mathsf", "mathit", "mathfrak",
                 "operatorname", "mbox", "boldsymbol", "bm", "widehat", "hat", "bar", "tilde",
                 "overline", "underline", "sqrt")
DROP_ARGUMENT = ("cref", "Cref", "ref", "eqref", "label", "uses", "cite", "begin", "end",
                 "lean", "leanok")


SYMBOLS = {
    "ell": "ℓ", "infty": "∞", "times": "×", "le": "≤", "leq": "≤", "ge": "≥", "geq": "≥",
    "ne": "≠", "neq": "≠", "circ": "∘", "star": "⋆", "top": "ᵀ", "to": "→", "in": "∈",
    "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "varepsilon": "ε", "epsilon": "ε",
    "lambda": "λ", "mu": "μ", "nu": "ν", "rho": "ρ", "sigma": "σ", "tau": "τ", "phi": "φ",
    "varphi": "φ", "omega": "ω", "kappa": "κ", "theta": "θ", "Lambda": "Λ", "Omega": "Ω",
    "max": "max", "min": "min", "sup": "sup", "inf": "inf", "tanh": "tanh", "exp": "exp",
}
BLACKBOARD = {"R": "ℝ", "C": "ℂ", "N": "ℕ", "Z": "ℤ", "Q": "ℚ", "1": "𝟙"}
OVER = {"dot": "\u0307", "hat": "\u0302", "bar": "\u0304", "tilde": "\u0303"}
SUBSCRIPT = dict(zip("0123456789+-pn", "₀₁₂₃₄₅₆₇₈₉₊₋ₚₙ"))
SUPERSCRIPT = dict(zip("0123456789+-nᵀ", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ⁿᵀ"))


def tex_to_text(s):
    """LaTeX reduced to plain text: accents and common symbols as Unicode, other macros dropped."""
    s = re.sub(r"\\(%s)\*?\s*(?:\[[^\]]*\])?\{[^{}]*\}" % "|".join(DROP_ARGUMENT), " ", s)
    # Accents: \"o, \"{o}, \v{s}, \c{c}; \dot x, \hat{x}.
    def accent(table):
        return lambda m: unicodedata.normalize("NFC", m.group(2) + table[m.group(1)])
    s = re.sub(r"\\([\"'`^~=.])\{?([A-Za-z])\}?", accent(ACCENTS), s)
    s = re.sub(r"\\([vcH])\{([A-Za-z])\}", accent(ACCENTS), s)
    s = re.sub(r"\\(dot|hat|bar|tilde)\s*\{?([A-Za-z])\}?", accent(OVER), s)
    s = s.replace("---", "—").replace("--", "–").replace("~", " ")
    s = s.replace("``", "“").replace("''", "”")
    s = re.sub(r"\\mathbb\s*\{(.)\}", lambda m: BLACKBOARD.get(m.group(1), m.group(1)), s)
    s = re.sub(r"\\([A-Za-z]+)", lambda m: SYMBOLS.get(m.group(1), m.group(0)), s)
    for _ in range(3):  # nested \emph{\textbf{...}}
        s = re.sub(r"\\(?:%s)\s*\{([^{}]*)\}" % "|".join(KEEP_ARGUMENT), r"\1", s)
    # x_1, x^{2}, \ell_\infty: Unicode where it exists, the plain characters otherwise.
    def script(m):
        table = SUBSCRIPT if m.group(1) == "_" else SUPERSCRIPT
        text = (m.group(2) if m.group(2) is not None else m.group(3)).strip()
        if m.group(1) == "^" and text == "T":
            return "ᵀ"
        if all(c in table for c in text):
            return "".join(table[c] for c in text)
        return text if text == "∞" else m.group(1) + text
    s = re.sub(r"([_^])(?:\{([^{}]*)\}|([^\s\\{}]))", script, s)
    s = re.sub(r"\\item\s*\[([^\]]*)\]", r" \1 ", s)
    s = re.sub(r"\\[A-Za-z]+\*?", " ", s)        # every other macro
    s = re.sub(r"\\(.)", lambda m: m.group(1) if m.group(1) in "%&#_{}$" else " ", s)
    s = re.sub(r"[${}]", "", s)
    return " ".join(s.split())


def normalise(s):
    """Lower case, no diacritics, every run of other characters one space.  As in search.js."""
    s = unicodedata.normalize("NFKD", s)
    s = "".join(c for c in s if not unicodedata.combining(c)).lower()
    return " ".join("".join(c if c.isalnum() else " " for c in s).split())


def new_words(text, *shown):
    """The words of `text` (normalised) that the normalised texts in `shown` do not contain."""
    seen = set(w for other in shown for w in other.split())
    return " ".join(sorted(w for w in set(text.split()) - seen
                           if len(w) > 1 and not w.isdigit()))


def slugify(s):
    return "-".join(normalise(s).split())


def html(s):
    """Text for an HTML page that Jekyll processes: HTML and Liquid special characters escaped."""
    s = s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")
    return s.replace("{", "&#123;").replace("}", "&#125;")


def inline_html(s):
    """`html(s)` with `code` and *emphasis* marked up, as the search page shows docstrings."""
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", html(s))
    return re.sub(r"\*([^*\s](?:[^*]*[^*\s])?)\*", r"<em>\1</em>", s)


def docs_url(name):
    """Liquid expression for the API documentation page of a declaration."""
    return "{{ '/docs/find/?pattern=%s#doc' | relative_url }}" % quote(name, safe=".")


# ---------------------------------------------------------------------------------------------
# Statements
#
# A blueprint statement is LaTeX.  The search page shows it: its text markup becomes HTML here,
# from the short list of tags search.js accepts, and its mathematics stays TeX, for MathJax.
# ---------------------------------------------------------------------------------------------

MATH_ENVIRONMENT = re.compile(r"\\begin\{(align|equation|gather|multline|alignat|flalign)(\*?)\}")
CREF = r"\\[cC]ref\{([^{}]*)\}"
HELD = re.compile("\x00(\\d+)\x00")       # a piece kept aside: mathematics, or a finished link
ROMAN = ("i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii")
COUNTERS = {"arabic": str, "roman": lambda n: ROMAN[n - 1], "Roman": lambda n: ROMAN[n - 1].upper(),
            "alph": lambda n: chr(96 + n), "Alph": lambda n: chr(64 + n)}


def escape(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def closing_brace(s, i):
    """Index of the `}` matching the `{` at `s[i]`, or -1."""
    depth, k = 0, i
    while k < len(s):
        if s[k] == "\\":
            k += 1
        elif s[k] == "{":
            depth += 1
        elif s[k] == "}":
            depth -= 1
            if not depth:
                return k
        k += 1
    return -1


def without_citation(statement):
    r"""The statement without the citation that ends it.

    Either `Reference: ...` to the end, or a last paragraph `<Author>, \emph{<Title>} ...`.
    """
    statement = re.split(r"\bReferences?:\s", statement)[0].rstrip()
    paragraphs = re.split(r"\n[ \t]*\n", statement)
    if len(paragraphs) > 1 and re.match(r"\s*[A-Z][^.$\\]{0,60}, \\emph\{[^{}]*\} \(", paragraphs[-1]):
        statement = statement[:len(statement) - len(paragraphs[-1])].rstrip()
    return statement


def hold_math(s, held):
    """`s` with each formula replaced by a marker; the formulas, escaped for HTML, go to `held`."""
    out, i, n = [], 0, len(s)

    def hold(j):
        held.append(escape(" ".join(s[i:j].split())))
        out.append(f"\x00{len(held) - 1}\x00")
        return j

    while i < n:
        environment = MATH_ENVIRONMENT.match(s, i) if s[i] == "\\" else None
        if environment:
            end = "\\end{%s%s}" % environment.groups()
            j = s.find(end, i)
            i = hold(n if j < 0 else j + len(end))
        elif s.startswith("\\[", i) or s.startswith("\\(", i):
            j = s.find("\\]" if s[i + 1] == "[" else "\\)", i)
            i = hold(n if j < 0 else j + 2)
        elif s[i] == "\\":
            out.append(s[i:i + 2])
            i += 2
        elif s[i] == "$":
            width = 2 if s.startswith("$$", i) else 1
            k, depth = i + width, 0
            while k < n and not (s[k] == "$" and depth <= 0):   # `$` inside \text{...} is nested
                depth += {"{": 1, "}": -1}.get(s[k], 0)
                k += 2 if s[k] == "\\" else 1
            i = hold(min(n, k + width))
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def resolve_crefs(s, titles, held, notes):
    r"""`s` without its `\cref`s.

    * A parenthesis that only cites, `(\cref{a})` or `(\cref{a}, \cref{b})`, goes, with the space
      before it.
    * In a parenthesis that says more, a citation at its start or after its last comma goes:
      `(\cref{a} with rate $c$)` becomes `(with rate $c$)`.
    * Anywhere else the sentence needs the citation, as in `the hypotheses of \cref{a}`: it
      becomes the title of the result, linked.
    """
    def link(m):
        labels = [l.strip() for l in m.group(1).split(",")]
        known = [l for l in labels if l in titles]
        if len(known) < len(labels):
            notes.append("\\cref to an unknown label: " + ", ".join(set(labels) - set(known)))
        links = []
        for label in known:
            held.append('<a data-ref="%s">%s</a>' % (escape(label).replace('"', "&quot;"),
                                                    escape(titles[label])))
            links.append(f"\x00{len(held) - 1}\x00")
        return " and ".join(links)

    def parenthesis(m):
        inner = m.group(2)
        if not re.search(CREF, inner):
            return m.group(0)
        inner = re.sub(r"^(?:\s*%s\s*(?:[,;:]|and\b)?)+\s*" % CREF, "", inner)
        inner = re.sub(r"(?:\s*(?:[,;:]|\band)\s*%s)+\s*$" % CREF, "", inner)
        return m.group(1) + "(" + inner + ")" if inner.strip() else ""

    s = re.sub(r"(\s*)\(([^()]*)\)", parenthesis, s)
    s = re.sub(CREF, link, s)
    return re.sub(r"[ \t]+([,.;:])", r"\1", s)


def inline_markup(s, notes):
    """Text-mode LaTeX without environments, as HTML."""
    out, i = [], 0
    while True:
        m = re.search(r"\\emph\{", s[i:])
        if not m:
            break
        start = i + m.start()
        end = closing_brace(s, i + m.end() - 1)
        if end < 0:
            break
        out += [plain_markup(s[i:start], notes), "<em>",
                inline_markup(s[i + m.end():end], notes), "</em>"]
        i = end + 1
    return "".join(out) + plain_markup(s[i:], notes)


def plain_markup(s, notes):
    def accent(m):
        return unicodedata.normalize("NFC", m.group(2) + ACCENTS[m.group(1)])
    s = re.sub(r"\{?\\([\"'`^~=.])\{?([A-Za-z])\}?\}?", accent, s)
    s = re.sub(r"\{?\\L\b\}?", "Ł", s)
    s = s.replace("\\dots", "…").replace("\\hfill", " ").replace("\\ ", " ")
    s = s.replace("---", "—").replace("--", "–").replace("~", "\u00a0")
    s = s.replace("``", "“").replace("''", "”").replace("`", "‘").replace("'", "’")
    unknown = re.compile(r"\\[A-Za-z]+\*?|\\.|[{}]")
    notes += [f"unsupported in text: {u}" for u in unknown.findall(s)]
    return escape(unknown.sub("", s))


def blocks_markup(s, notes):
    """Text-mode LaTeX as HTML blocks: paragraphs and lists."""
    out, i = [], 0
    while True:
        m = re.search(r"\\begin\{(enumerate|itemize)\}(\[[^\]]*\])?", s[i:])
        if not m:
            break
        start, depth, k = i + m.start(), 1, i + m.end()
        while depth:   # the matching \end: lists nest
            edge = re.search(r"\\(begin|end)\{(?:enumerate|itemize)\}", s[k:])
            if not edge:
                notes.append("list without its \\end")
                return "".join(out) + paragraphs_markup(s[i:], notes)
            depth += 1 if edge.group(1) == "begin" else -1
            body_end, k = k + edge.start(), k + edge.end()
        out += [paragraphs_markup(s[i:start], notes),
                list_markup(m.group(1), m.group(2) or "", s[i + m.end():body_end], notes)]
        i = k
    return "".join(out) + paragraphs_markup(s[i:], notes)


def paragraphs_markup(s, notes):
    for environment in re.findall(r"\\(?:begin|end)\{[^}]*\}", s):
        notes.append(f"unsupported in text: {environment}")
    s = re.sub(r"\\(?:begin|end)\{[^}]*\}(?:\[[^\]]*\])?", " ", s)
    paragraphs = [inline_markup(p, notes).strip() for p in re.split(r"\n[ \t]*\n", s)]
    return "".join(f"<p>{p}</p>" for p in paragraphs if p)


def list_markup(environment, options, body, notes):
    # Split at the \item of this list, not at those of a list inside it.
    items, depth, last = [], 0, None
    for m in re.finditer(r"\\(begin|end)\{(?:enumerate|itemize)\}|\\item\b[ \t]*(\[[^\]]*\])?", body):
        if m.group(1):
            depth += 1 if m.group(1) == "begin" else -1
        elif not depth:
            if last is None and body[:m.start()].strip():
                notes.append("text before the first \\item")
            if last is not None:
                items.append((last.group(2), body[last.end():m.start()]))
            last = m
    if last is not None:
        items.append((last.group(2), body[last.end():]))

    pattern = re.search(r"label=([^,\]]*)", options)
    if options and not pattern:
        notes.append(f"unsupported list options: {options}")
    labelled = bool(pattern) or any(label for label, _ in items)
    out = []
    for n, (label, text) in enumerate(items, 1):
        content = blocks_markup(text, notes)
        if content.count("<p>") == 1 and content.startswith("<p>") and content.endswith("</p>"):
            content = content[3:-4]          # one paragraph: no <p> inside the item
        if not labelled:
            out.append(f"<li>{content}</li>")
            continue
        if label:
            label = label[1:-1]
        elif pattern:
            label = re.sub(r"\\(arabic|roman|Roman|alph|Alph)\*",
                           lambda m: COUNTERS[m.group(1)](n), pattern.group(1))
        else:
            label = f"{n}." if environment == "enumerate" else "•"
        out.append(f'<li><span class="label">{inline_markup(label, notes)}</span> {content}</li>')
    if labelled:
        return '<ol class="labelled">%s</ol>' % "".join(out)
    tag = "ol" if environment == "enumerate" else "ul"
    return f"<{tag}>%s</{tag}>" % "".join(out)


def statement_html(statement, titles, notes):
    """A LaTeX statement as HTML: <p>, <em>, <ol>, <ul>, <li>, a label <span>, a reference <a>.

    Every character of the source is escaped; these tags and the <code> of `docstring_html` are
    the only markup, and search.js refuses anything else.  Formulas keep their TeX source and
    delimiters.
    """
    held = []
    s = hold_math(without_citation(statement), held)
    s = resolve_crefs(s, titles, held, notes)

    def tuck(m):  # "\[ ... \] (\cref{a})." leaves the full stop alone on a line: put it inside
        n = int(m.group(1))
        if not held[n].endswith("\\]"):
            return m.group(0)
        held[n] = held[n][:-2].rstrip() + m.group(2) + " \\]"
        return f"\x00{n}\x00"
    s = re.sub("\x00(\\d+)\x00\\s*([.,;:])", tuck, s)
    out = blocks_markup(s, notes)
    out = re.sub(r"\s+", " ", out)
    out = re.sub(r"\s+(</(?:p|li|em)>)", r"\1", re.sub(r"(<(?:p|li)>)\s+", r"\1", out))
    return HELD.sub(lambda m: held[int(m.group(1))], out)


def docstring_html(doc):
    """A docstring as HTML: its paragraphs as <p>, `code` as <code>, everything else escaped."""
    paragraphs = [" ".join(p.split()) for p in re.split(r"\n[ \t]*\n", doc) if p.strip()]
    return "".join("<p>%s</p>" % re.sub(r"`([^`]+)`", r"<code>\1</code>", escape(p))
                   for p in paragraphs)


def statement_text(markup):
    """The text of a statement's HTML that the search matches: no tags, no TeX command names.

    search.js computes the same from the index.
    """
    text = re.sub(r"<[^>]*>", " ", markup)
    text = text.replace("&lt;", "<").replace("&gt;", ">").replace("&quot;", '"').replace("&amp;", "&")
    return normalise(re.sub(r"\\[A-Za-z]+", " ", text))


def read_macros(path):
    r"""The `\newcommand`s of the blueprint, in the form MathJax takes: {name: [body, arity]}."""
    macros, text = {}, path.read_text(encoding="utf-8")
    for m in re.finditer(r"^\\(?:re)?newcommand\{?\\([A-Za-z]+)\}?(?:\[(\d)\])?(?=\{)", text, re.M):
        end = closing_brace(text, m.end())
        body = text[m.end() + 1:end]
        macros[m.group(1)] = [body, int(m.group(2))] if m.group(2) else body
    return macros


# ---------------------------------------------------------------------------------------------
# The blueprint's outline
# ---------------------------------------------------------------------------------------------

def read_outline(path):
    r"""Chapters of content.tex: title, slug, page, and sections with title, page and labels.

    Numbering assumption: plasTeX (split-level 1 in plastex.cfg) writes one page per chapter and
    one per section, `sectNNNN.html`, numbered from 1 in the order of the document; subsections
    stay on their section's page.  A node `\inputleannode{label}` is on the page of the section
    (or, before the first section, of the chapter) it is input under, at the anchor `#label`.
    Nothing checks this at build time: it was compared with the deployed table of contents and
    with the anchors of every deployed page.
    """
    chapters, page = [], 0
    text = re.sub(r"(?m)(?<!\\)%.*$", "", path.read_text(encoding="utf-8"))
    for m in re.finditer(r"\\(chapter|section)\*?(?=\{)|\\inputleannode\{([^}]*)\}", text):
        if m.group(2):
            if chapters:
                chapters[-1]["sections"][-1]["labels"].append(m.group(2))
            continue
        end = closing_brace(text, m.end())
        title = text[m.end() + 1:end]
        title = re.sub(r"\\texorpdfstring\{((?:[^{}]|\{[^{}]*\})*)\}\{[^{}]*\}", r"\1", title)
        title, page = tex_to_text(title).replace("'", "’"), page + 1
        if m.group(1) == "chapter":
            chapters.append(dict(title=title, slug=slugify(title), page=page, number=len(chapters) + 1,
                                 sections=[dict(title="", number=0, page=page, labels=[])]))
        elif chapters:
            sections = chapters[-1]["sections"]
            sections.append(dict(title=title, number=len(sections), page=page, labels=[]))
    return chapters


def blueprint_url(page, label=""):
    """Liquid expression for a page of the blueprint."""
    return "{{ '/blueprint/sect%04d.html%s' | relative_url }}" % (page, "#" + label if label else "")


# ---------------------------------------------------------------------------------------------
# Textbook pages
# ---------------------------------------------------------------------------------------------

NUMBER = re.compile(r"(?<![\w.])(?:[A-Z]?(\d+)|([A-Z]))\.(\d+)(?:\.(\d+))?")


def item_key(item):
    """Chapter and sort key of a reference item.

    "Theorem 5.7", "Exercise E3.25" and "equation (5.12)" are in chapter 5, 3 and 5; "Theorem
    A.1" is in appendix "A"; "Chapter 12" alone is in chapter 12; anything else has chapter None.
    """
    m = NUMBER.search(item)
    if m:
        chapter = int(m.group(1)) if m.group(1) else m.group(2)
        return chapter, (int(m.group(3)), int(m.group(4) or 0), item)
    m = re.match(r"Chapter (\d+)\b", item)
    if m:
        return int(m.group(1)), (0, 0, item)
    return None, (0, 0, item)


def chapter_order(chapter):
    return (2, 0, "") if chapter is None else (0, chapter, "") if isinstance(chapter, int) \
        else (1, 0, chapter)


def chapter_heading(chapter):
    """Heading and anchor of a chapter group."""
    if chapter is None:
        return "Other", "other"
    if isinstance(chapter, int):
        return f"Chapter {chapter}", f"chapter-{chapter}"
    return f"Appendix {chapter}", f"appendix-{chapter.lower()}"


def result_cells(row):
    return ('<td><a href="%s">%s</a></td><td><code>%s</code></td>'
            % (docs_url(row["name"]), html(row["title"] or row["name"]), html(row["name"])))


def book_table(entries, grouped=True):
    """Rows `item -> result` of one source, grouped by chapter if `grouped`."""
    groups = defaultdict(list)
    for item, row in entries:
        chapter, key = item_key(item)
        if not grouped:
            chapter, key = None, (chapter_order(chapter), key)
        groups[chapter].append((key, row["name"], item, row))
    out = []
    chapters = sorted(groups, key=chapter_order)
    for chapter in chapters:
        if len(chapters) > 1:
            out.append('<h2 id="%s">%s</h2>' % chapter_heading(chapter)[::-1])
        out.append('<div class="table-scroll"><table class="listing">')
        out.append("<thead><tr><th>Item</th><th>Result</th><th>Lean name</th></tr></thead><tbody>")
        for _, _, item, row in sorted(groups[chapter], key=lambda e: e[:2]):
            out.append(f"<tr><td>{inline_html(item)}</td>{result_cells(row)}</tr>")
        out.append("</tbody></table></div>")
    return chapters, "\n".join(out)


def page(title, body, **front):
    lines = ["---", "layout: default", "title: " + json.dumps(title, ensure_ascii=False)]
    lines += [f"{k}: {json.dumps(v, ensure_ascii=False)}" for k, v in front.items()]
    return "\n".join(lines + ["---", body, ""])


def source_slug(source):
    """`bullo-contraction-theory`: the first author's last name and two words of the title."""
    author, title, _ = source
    words = [w for w in normalise(title).split() if w not in STOP]
    return slugify(" ".join([author.split(" and ")[0].split()[-1]] + words[:2]))


def write_textbooks(rows, sources):
    """`sources`: list of (author, title, edition), as indexed by the rows' refs."""
    shutil.rmtree(TEXTBOOKS, ignore_errors=True)
    TEXTBOOKS.mkdir(parents=True)
    by_source = defaultdict(list)
    for row in rows:
        for ref in row["refs"]:
            if "source" in ref:
                by_source[ref["source"]].append((ref["item"], row))
    slugs = {}
    for k, source in enumerate(sources):
        slug = source_slug(source)
        if slug in slugs.values():
            slug += "-" + slugify(source[2])
        slugs[k] = slug
    unknown = BOOK_PAGES - set(slugs.values())
    if unknown:
        raise SystemExit(f"BOOK_PAGES names no source: {sorted(unknown)}")
    order = sorted((k for k in by_source if slugs[k] in BOOK_PAGES),
                   key=lambda k: (-len(by_source[k]), sources[k]))

    index = ['<section class="wrap page">', "<h1>Textbooks</h1>",
             '<p class="intro">The results that follow these books, in the order of the book. '
             "A result that cites another source shows the citation in its documentation and in "
             "the search results.</p>",
             '<div class="table-scroll"><table class="listing">',
             "<thead><tr><th>Author</th><th>Title</th><th>Edition</th><th>Results</th></tr></thead>",
             "<tbody>"]
    for k in order:
        author, title, edition = sources[k]
        link = '<a href="{{ \'/textbooks/%s/\' | relative_url }}">%s</a>' % (slugs[k], html(title))
        index.append(f"<tr><td>{html(author)}</td><td><cite>{link}</cite></td>"
                     f"<td>{html(edition)}</td><td>{len(by_source[k])}</td></tr>")
    index += ["</tbody></table></div>", "</section>"]
    (TEXTBOOKS / "index.html").write_text(
        page("Textbooks", "\n".join(index), permalink="/textbooks/"), encoding="utf-8")

    for k in order:
        author, title, edition = sources[k]
        chapters, table = book_table(by_source[k])
        body = ['<section class="wrap page">',
                '<p class="crumb"><a href="{{ \'/textbooks/\' | relative_url }}">Textbooks</a></p>',
                f"<h1>{html(author)}, <cite>{html(title)}</cite></h1>",
                f'<p class="intro">{html(edition)}. {len(by_source[k])} results in ControlLib '
                "cite this book. Each links to its Lean documentation.</p>"]
        if len(chapters) > 1:
            links = ['<a href="#%s">%s</a>' % chapter_heading(c)[::-1] for c in chapters]
            body.append('<p class="toc">' + " ".join(links) + "</p>")
        body += [table, "</section>"]
        (TEXTBOOKS / f"{slugs[k]}.html").write_text(
            page(f"{author}, {title}", "\n".join(body), permalink=f"/textbooks/{slugs[k]}/"),
            encoding="utf-8")
    return slugs, {k: len(v) for k, v in by_source.items()}


# ---------------------------------------------------------------------------------------------
# Topic pages
# ---------------------------------------------------------------------------------------------

def demote(markdown, levels):
    """Markdown with its headings `levels` deeper (outside code fences), at most level 6."""
    out, fenced = [], False
    for line in markdown.split("\n"):
        if line.lstrip().startswith("```"):
            fenced = not fenced
        m = None if fenced else re.match(r"(#+)(\s.*)$", line)
        out.append("#" * min(len(m.group(1)) + levels, 6) + m.group(2) if m else line)
    return "\n".join(out)


def place_files(chapters, rows):
    """For each chapter and section, the Lean files listed there; and what does not fit.

    A file is listed once: under the section that inputs most of its nodes, the earliest on a tie.
    """
    position = {}
    for c, chapter in enumerate(chapters):
        for s, section in enumerate(chapter["sections"]):
            for k, label in enumerate(section["labels"]):
                position.setdefault(label, (c, s, k))
    nodes = defaultdict(list)                  # file -> positions of its nodes
    for row in rows:
        if row["label"] in position:
            nodes[row["file"]].append(position[row["label"]])
    files = defaultdict(list)                  # (chapter, section) -> [(first node there, file)]
    for file, places in nodes.items():
        count = defaultdict(int)
        for c, s, _ in places:
            count[c, s] += 1
        best = min(count, key=lambda cs: (-count[cs], cs))
        files[best].append((min(k for c, s, k in places if (c, s) == best), file))
    known = {row["label"] for row in rows}
    report = dict(
        spanning=sorted((file, sorted({chapters[c]["title"] for c, _, _ in places}))
                        for file, places in nodes.items() if len({c for c, _, _ in places}) > 1),
        unplaced=sorted(set(p.relative_to(ROOT).as_posix() for p in SRC.rglob("*.lean")) - set(nodes)),
        not_input=sorted(row["label"] for row in rows if row["label"] not in position),
        no_row=sorted(label for label in position if label not in known))
    return {key: [file for _, file in sorted(found)] for key, found in files.items()}, report


def results(n):
    return "1 result" if n == 1 else f"{n} results"


def write_topics(chapters, files):
    shutil.rmtree(TOPICS, ignore_errors=True)
    TOPICS.mkdir(parents=True)
    index = ['<section class="wrap page">', "<h1>Topics</h1>",
             '<p class="intro">The library by chapter, in the order of the '
             '<a href="{{ \'/blueprint/\' | relative_url }}">theorems</a>. Each chapter page lists '
             "the Lean files behind its sections, with what to import and what each file "
             "contains.</p>"]
    for c, chapter in enumerate(chapters):
        number, slug = chapter["number"], chapter["slug"]
        sections = [s for s in chapter["sections"] if s["title"]]
        total = sum(len(s["labels"]) for s in chapter["sections"])
        link = "{{ '/topics/%s/' | relative_url }}" % slug
        index += [f'<h2><a href="{link}">{number} {html(chapter["title"])}</a></h2>',
                  f'<p class="count">{results(total)}</p>', '<ul class="sections">']
        index += [f'<li><a href="{link}#section-{number}-{s["number"]}">{number}.{s["number"]} '
                  f'{html(s["title"])}</a> <span class="count">{len(s["labels"])}</span></li>'
                  for s in sections]
        index.append("</ul>")

        toc, body = [], []
        for s, section in enumerate(chapter["sections"]):
            here = files.get((c, s), [])
            if section["title"]:
                anchor = f"section-{number}-{section['number']}"
                heading = f"{number}.{section['number']} {{% raw %}}{section['title']}{{% endraw %}}"
                toc.append(f"* [{heading}](#{anchor})")
                body += [f"\n## {heading}\n{{: #{anchor}}}\n",
                         f"{results(len(section['labels']))}. [Statements and proof sketches]"
                         f"({blueprint_url(section['page'])})\n{{: .count}}\n"]
            for file in here:
                path = ROOT / file
                module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
                title, doc = module_doc(path)
                anchor = slugify(module[len("ControlLib."):])
                indent = "  " if section["title"] else ""
                toc.append(f"{indent}* [{{% raw %}}{title or path.stem}{{% endraw %}}](#{anchor})")
                body += [f"\n### {{% raw %}}{title or path.stem}{{% endraw %}}\n{{: #{anchor}}}\n",
                         f"```lean\nimport {module}\n```\n"]
                if doc:
                    body.append("{% raw %}\n" + demote(doc, 2).replace("{% endraw %}", "")
                                + "\n{% endraw %}\n")
        n_files = sum(len(files.get((c, s), [])) for s in range(len(chapter["sections"])))
        head = ['<p class="crumb"><a href="{{ \'/topics/\' | relative_url }}">Topics</a></p>', "",
                f"# {chapter['title']}", "",
                f"Chapter {number} of the theorems: {results(total)} in {len(sections)} sections. "
                f"[Statements and proof sketches]({blueprint_url(chapter['page'])}) · "
                f"[Search within this chapter]({{{{ '/search/?chapter={slug}' | relative_url }}}})", "",
                f"Below, the {n_files} Lean files behind the chapter, each with the line that "
                "imports it and its own summary. A file is listed once, under the section that "
                "states most of its results.", ""]
        text = "\n".join(head + toc + body)
        text = '<section class="wrap page prose" markdown="1">\n\n' + text + "\n\n</section>"
        (TOPICS / f"{slug}.md").write_text(
            page(chapter["title"], text, permalink=f"/topics/{slug}/"), encoding="utf-8")
    index.append("</section>")
    (TOPICS / "index.html").write_text(
        page("Topics", "\n".join(index), permalink="/topics/"), encoding="utf-8")


# ---------------------------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------------------------

STOP = {"a", "an", "and", "for", "in", "is", "of", "on", "or", "the", "to", "with"}


def main():
    problems = []
    rows, plain = [], []   # the declarations with a blueprint node, and the other public ones
    for path in sorted(SRC.rglob("*.lean")):
        for r in parse_file(path, problems):
            (rows if "label" in r else plain).append(r)
    rows.sort(key=lambda r: (r["name"], r["file"], r["line"]))

    # Sources of the references, numbered in sorted order.
    unparsed = [(r, ref["text"]) for r in rows for ref in r["refs"] if "text" in ref]
    sources = sorted({(ref["author"], ref["title"], ref["edition"])
                      for r in rows for ref in r["refs"] if "author" in ref})
    number = {s: k for k, s in enumerate(sources)}
    for r in rows:
        r["refs"] = [dict(source=number[ref["author"], ref["title"], ref["edition"]],
                          item=ref["item"]) if "author" in ref else ref for ref in r["refs"]]
    slugs, counts = write_textbooks(rows, sources)

    chapters = read_outline(CONTENT)
    files, report = place_files(chapters, rows)
    write_topics(chapters, files)
    pages = {label: section["page"] for chapter in chapters for section in chapter["sections"]
             for label in section["labels"]}

    titles = {r["label"]: r["title"] or r["name"] for r in rows}
    index_rows, unsupported = [], []
    for r in rows:
        notes = []
        row = {k: r[k] for k in ("name", "kind", "env", "file", "line", "label", "title")}
        row["statement"] = statement_html(r["statement"], titles, notes)
        unsupported += [(r, note) for note in sorted(set(notes))]
        name = r["name"] + " " + re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", r["name"])
        row["doc"] = new_words(normalise(r["doc"]), normalise(r["title"]), normalise(name),
                               statement_text(row["statement"]))
        if r["refs"]:
            row["refs"] = [[ref["source"], ref["item"]] if "source" in ref else [-1, ref["text"]]
                           for ref in r["refs"]]
        if r["label"] in pages:
            row["page"] = pages[r["label"]]
        index_rows.append({k: v for k, v in row.items() if v != ""})
    for r in plain:
        row = {k: r[k] for k in ("name", "kind", "env", "file", "line")}
        row["statement"] = docstring_html(r["docstring"])
        index_rows.append({k: v for k, v in row.items() if v != ""})
    index_rows.sort(key=lambda row: (row["name"], row["file"], row["line"]))
    index = dict(
        sources=[dict(author=a, title=t, edition=e, slug=slugs[k],
                      page=slugs[k] in BOOK_PAGES)
                 for k, (a, t, e) in enumerate(sources)],
        chapters=[dict(slug=c["slug"], title=c["title"], first=c["page"],
                       last=c["sections"][-1]["page"]) for c in chapters],
        macros=read_macros(MACROS),
        rows=index_rows)
    INDEX.parent.mkdir(parents=True, exist_ok=True)
    # written whole, then moved: scripts/search.js may be reading the index meanwhile
    partial = INDEX.with_name(INDEX.name + ".partial")
    partial.write_text(json.dumps(index, ensure_ascii=False, separators=(",", ":")) + "\n",
                       encoding="utf-8")
    partial.replace(INDEX)

    names = defaultdict(list)
    for r in rows:
        names[r["name"]].append(f"{r['file']}:{r['line']}")
    for name, places in sorted(names.items()):
        if len(places) > 1:
            problems.append(f"name {name} declared {len(places)} times: {', '.join(places)}")

    n_sections = sum(1 for c in chapters for s in c["sections"] if s["title"])
    print(f"{len(rows)} rows from {len(list(SRC.rglob('*.lean')))} files, and "
          f"{len(plain)} public declarations without a node "
          f"({sum(1 for r in plain if not r['docstring'])} of them without a docstring)")
    print(f"{sum(1 for r in rows if r['refs'])} rows with a reference, "
          f"{len(sources)} sources, {len(unparsed)} references not in the standard form")
    print(f"{INDEX.relative_to(ROOT)}: {INDEX.stat().st_size / 1e6:.2f} MB")
    print(f"textbooks: {len(BOOK_PAGES)} pages and an index")
    print(f"topics: {len(chapters)} chapters, {n_sections} sections, "
          f"{sum(len(f) for f in files.values())} files placed; "
          f"{len(pages)} labels input in content.tex")
    for r, text in unparsed:
        print(f"  reference not in the standard form: {r['file']}:{r['line']}: {text[:100]}")
    for r, note in unsupported:
        print(f"  statement not fully converted: {r['file']}:{r['line']} ({r['label']}): {note}")
    for p in problems:
        print(f"  could not parse: {p}")
    for file, where in report["spanning"]:
        print(f"  file with nodes in several chapters: {file}: {'; '.join(where)}")
    for file in report["unplaced"]:
        print(f"  file with no node in content.tex: {file}")
    for label in report["not_input"]:
        print(f"  label not input in content.tex: {label}")
    for label in report["no_row"]:
        print(f"  label input in content.tex without a row: {label}")

    if not rows:
        print("no blueprint node found", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
