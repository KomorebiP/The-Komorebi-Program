"""Source-bound HTML reading edition of the audited Machine Societies II monograph."""
import hashlib
import json
from pathlib import Path
import re

WORK = "monographs-machine-societies-ii"
ROOT = "monographs/machine-societies-ii/"
BASE = ROOT + "manuscript_v102/"
MAIN = BASE + "manuscript.tex"
LAYOUT = BASE + "layout.tex"
BIB = BASE + "chapters/05_appendices.tex"
PREFIX = "read/" + WORK + "/"
DATA = json.loads(Path(__file__).with_name("machine_societies_ii_sections.json").read_bytes())
CHAPTERS = DATA["chapters"]
ALT = json.loads(Path(__file__).with_name("machine_societies_ii_figures.json").read_bytes())
BOOK = dict(
    work=WORK, label="Machine Societies II", title="Machine Societies II: Labor, Control, Discovery, and Exchange",
    base=BASE, main=MAIN, macro_source=LAYOUT, bib=BIB, custom_reader="machine_societies_ii",
    chapters=CHAPTERS, index=PREFIX + "index.html", bib_page=PREFIX + "references.html",
    contents_groups=DATA["groups"], main_chapters=60, number_floats=True, show_figure_numbers=True,
    statement_navigation=True, reader_controls=True, inline_bibliography=True, footer_index_only=True,
    required_macros=["R", "N", "E", "ind", "A", "F", "C", "K", "I", "Policy"],
    figure_receipts="assets/figures/machine-societies-ii/figures.json",
    reading_introduction="Read the audited monograph by Komorebi P. The edition includes 60 main sections, 14 appendices, all 49 propositions and written proofs, and four figures.",
    reading_note="Revision 1.0.2. The source links lead to the audited LaTeX and verification materials. The propositions apply to their stated models. This reading edition adds no proof review or Lean execution.",
)
PRINTED = DATA["labels"]


def display_math(text):
    """Adapt the two numbered display wrappers for MathJax."""
    return (text.replace(r"\begin{equation}", r"\[").replace(r"\end{equation}", r"\]")
            .replace(r"\begin{align}", r"\begin{align*}").replace(r"\end{align}", r"\end{align*}"))


def source_math(raw, spec):
    from readable_chapters import chapter_text, original_math
    return original_math(display_math(chapter_text(raw, spec)))


def normalize(raw):
    from quantum_reading import rewrite, mask
    from readable_chapters import clean_tex, MATH_PATTERN
    text = clean_tex(raw)
    text = rewrite(text, "paperpart", 2, lambda n, title: r"\part*{Part " + n + ". " + title + "}")
    text = rewrite(text, "hypertarget", 2, lambda key, body: body)
    text = rewrite(text, "hyperlink", 2, lambda key, _body: r"\ref{nav:" + key.removeprefix("result:") + "}")
    text = rewrite(text, "pageref", 1, lambda key: r"\hyperref[" + key + "]{" + PRINTED[key][1] + "}")
    text = rewrite(text, "shortstack", 1, lambda body: body.replace(r"\\", " "))
    text = rewrite(text, "mbox", 1, lambda body: body)
    text = re.sub(r"\[leftmargin=2\.8em,labelwidth=2em\]", lambda m: mask(m[0]), text)
    text = re.sub(r"\\smallskip\b", lambda m: mask(m[0]), text)
    text = re.sub(r"\\begin\{thesisbox\}", lambda m: r"\begin{keyidea}[title={Model summary}]", text)
    text = text.replace(r"\end{thesisbox}", r"\end{keyidea}")
    if text.count("\n") != raw.count("\n"):
        raise ValueError("Machine Societies II translation moved source lines")
    text = display_math(text)
    # The manuscript's bracketed E/S keys are citations in prose.
    chunks = []
    start = 0

    def cite(prose):
        return re.sub(r"(?<!\\item)\[([ES]\d+)\]", lambda m: r"\cite{" + m[1] + "}", prose)

    for match in MATH_PATTERN.finditer(text):
        chunks.extend((cite(text[start:match.start()]), match[0]))
        start = match.end()
    chunks.append(cite(text[start:]))
    return "".join(chunks)


def number_displays(raw, start):
    """Recover continuous print equation numbers and authenticate the labeled rows."""
    from readable_chapters import clean_tex, MATH_PATTERN, split_cells
    commands = re.compile(r"\\begin\{(equation|align)\}(.*?)\\end\{\1\}|" + MATH_PATTERN.pattern, re.S)
    result = {}
    for i, match in enumerate(commands.finditer(clean_tex(raw))):
        if match[1] is None:
            continue
        body = match[2]
        if match[1] == "align":
            body = re.sub(r"\\begin\{(\w+)\}.*?\\end\{\1\}",
                          lambda nested: nested[0].replace(r"\\", "  "), body, flags=re.S)
        rows = [body] if match[1] == "equation" else split_cells(body, r"\\")
        numbers = []
        for row in rows:
            start += 1
            number = str(start)
            for label in re.findall(r"\\label\{([^}]+)\}", row):
                if PRINTED[label][0] != number:
                    raise ValueError(f"Printed equation number differs at {label}: {number} != {PRINTED[label][0]}")
            numbers.append(number)
        result[i] = numbers
    return result, start


def source_specs(load):
    for path, digest in DATA["source_sha256"].items():
        if hashlib.sha256(load(path)).hexdigest() != digest:
            raise ValueError("Machine Societies II source differs: " + path)
    return CHAPTERS


def references(text):
    entries = []
    for block in re.finditer(r"\\begin\{description\}(?:\[[^\]]+\])?(.*?)\\end\{description\}", text, re.S):
        body = block[1]
        items = list(re.finditer(r"\\item\[([SE]\d+)\]", body))
        for i, item in enumerate(items):
            end = items[i + 1].start() if i + 1 < len(items) else len(body)
            entries.append(dict(key=item[1], line=text.count("\n", 0, block.start(1) + item.start()) + 1,
                                body=body[item.end():end].strip()))
    if [r["key"] for r in entries] != [f"{code}{i}" for code, count in (("S", 15), ("E", 16)) for i in range(1, count + 1)]:
        raise ValueError("Machine Societies II reference inventory differs")
    return entries


def prepare_book(reader, config):
    import readable_chapters as reading
    from reader_figure_assets import prepare as prepare_figures

    def load(path):
        record = reader.add(path)
        if not record:
            raise ValueError("Missing retained Machine Societies II source: " + path)
        return reader.site.read_source(record)

    source_specs(load)
    main = load(MAIN).decode("utf-8")
    macros = reading.manuscript_macros(load(LAYOUT).decode("utf-8"), config["required_macros"])
    refs = references(load(BIB).decode("utf-8"))
    propositions = {(row["source"], row["line"]): row for row in DATA["propositions"]}
    seen = set()
    labels = {}
    chapters = []
    figure = equation = 0
    subsection = 0
    equations = {key: value[0] for key, value in PRINTED.items() if key.startswith("eq:")}
    for spec in config["chapters"]:
        source = spec["source"]
        raw = load(source)
        selected = reading.chapter_text(raw.decode("utf-8"), spec)
        state = dict(section=spec["section_offset"], appendix=spec["appendix"], figure=figure,
                     number_floats=True, subsection=subsection if not spec["section_heading"] else 0)
        chapter = reading.Chapter(normalize(selected), macros, state=state, check_refs=False)
        chapter.url, chapter.base, chapter.source = spec["url"], BASE, source
        chapter.table_config = config
        chapter.table_aids_used, chapter.nested_tables = set(), []
        chapter.allow_prose_groups = True
        chapter.equation_numbers = equations
        chapter.display_equation_numbers, equation = number_displays(selected, equation)
        subsection = chapter.subsection
        chapter.proof_pairs = {}
        chapter.bibliography_url = config["bib_page"]
        chapter.citations = {r["key"]: (r["key"], chapter.relative(config["bib_page"]) + "#ref-" + r["key"]) for r in refs}
        figure = chapter.figure
        for i, node in enumerate(chapter.nodes):
            node["url"] = chapter.url
            if node["kind"] == "proposition":
                row = propositions[source, node["line"]]
                key = row["label"]
                seen.add((source, node["line"]))
                node["number"] = row["number"]
                if key not in node["labels"]:
                    old = chapter.labels[key]
                    old["labels"].remove(key)
                    chapter.labels[key] = node
                    node["labels"].append(key)
                proof = chapter.nodes[i + 1]
                if proof["kind"] != "proof":
                    raise ValueError("Missing proof after proposition " + row["number"])
                chapter.proof_pairs[node["id"]] = proof["id"]
            if node["kind"] == "figure":
                stem = re.search(r"figures/([^/{}]+)\.pdf", node["body"])[1]
                node["alt"] = ALT[stem]
        for key, node in chapter.labels.items():
            if key in labels or key not in PRINTED:
                raise ValueError("Unexpected manuscript label: " + key)
            number = node["number"] if key.startswith("nav:foundation-") else PRINTED[key][0]
            if key in equations:
                labels[key] = dict(node, equation_number=number, plain_reference_label=number,
                                   reference_label="Equation (" + number + ")")
            else:
                label = reading.KIND_NAMES.get(node["kind"], node["kind"].capitalize())
                labels[key] = dict(node, plain_reference_label=number, reference_label=label + " " + number)
        chapters.append((spec, raw, chapter))
    if seen != set(propositions) or len(seen) != 49 or figure != 4 or equation != 228:
        raise ValueError("Incomplete Machine Societies II conversion")
    for _, _, chapter in chapters:
        chapter.labels = labels
        chapter.validate_references()
    return dict(config=config, chapters=chapters, references=refs, macros=macros, main=main,
                figure_assets=prepare_figures(reader, config, chapters))
