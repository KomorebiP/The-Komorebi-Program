"""Publication regressions for Machine Societies II."""
import hashlib
import json
from pathlib import Path
import posixpath
import tempfile
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch
from urllib.parse import unquote, urlsplit

import readable_chapters as reading
from build_reader_site import Site
from check_reader_site import Page, check_readable_chapter
from machine_societies_ii_reading import BOOK, CHAPTERS, ROOT, MAIN, WORK, source_specs
from reader_documents import ReadingDocuments, source_lines
from reading_navigation import verify as verify_navigation

REPOSITORY = Path(__file__).resolve().parents[1]


def render_volume(output):
    site = SimpleNamespace(root=REPOSITORY, output=output, revision="machine-societies-ii-test",
                           search=[], cache=None, assessments={}, editorial_editions={})
    for method in ("rel", "write", "page", "read_source"):
        setattr(site, method, lambda *args, _method=method, **kwargs: getattr(Site, _method)(site, *args, **kwargs))
    reader = ReadingDocuments.__new__(ReadingDocuments)
    reader.site = site
    reader.owned, reader.records, reader.images, reader.inclusions = {}, {}, {}, {}
    reader.learning = {"learning_topics": []}
    reader.claims_by_source, reader.claims_by_module = {}, {}
    reader.manuscript_roots = {WORK: MAIN}
    receipt = json.loads((REPOSITORY / f"manifests/source-imports/{WORK}.json").read_bytes())
    for row in receipt["files"]:
        name = ROOT + row["path"]
        reader.owned[name] = dict(row, repository_path=name, work=WORK)
    reader.add(ROOT + "release/Komorebi_Machine_Societies_II_Monograph_v1.0.2.pdf", "Read PDF")
    reading.prepare(reader)
    reading.render(reader)
    for record in reader.records.values():
        raw = reader.site.read_source(record)
        path = output / record["file_url"]
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        if record["format"] == "source":
            reader.site.page(record["url"], record["title"], "<h1>" + record["title"] + "</h1>" + source_lines(raw.decode("utf-8")))
        elif record["format"] == "pdf":
            viewer = reader.site.rel(record["file_url"], record["url"])
            reader.site.page(record["url"], record["title"], f'<h1>Audited PDF</h1><a href="{viewer}">Download PDF</a>')
    return reader


class MachineSocietiesIIReadingTests(TestCase):
    def test_complete_volume_and_links(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(reading, "BOOKS", {WORK: BOOK}), patch.object(reading, "CHAPTERS", CHAPTERS):
            output = Path(folder)
            reader = render_volume(output)
            pages = {p.relative_to(output).as_posix(): Page(p.read_text(encoding="utf-8")) for p in output.rglob("*.html")}
            documents = dict(files=list(reader.records.values()), images=list(reader.images.values()))
            self.assertEqual(check_readable_chapter(output, documents, pages), 2083)
            self.assertEqual(len(CHAPTERS), 79)
            self.assertEqual(verify_navigation(output, pages, documents),
                             dict(editions=1, reading_pages=80, navigation_controls=160))
            book = reader.readable_books[WORK]
            chapters = [chapter for _, _, chapter in book["chapters"]]
            self.assertEqual(sum(len(c.proof_pairs) for c in chapters), 49)
            self.assertEqual(len(book["references"]), 31)
            self.assertEqual(len(reader.images), 4)
            numbers = [n for c in chapters for sequence in c.display_equation_numbers.values() for n in sequence]
            self.assertEqual(numbers, list(map(str, range(1, 229))))
            for spec in CHAPTERS:
                page = pages[spec["url"]]
                self.assertEqual((page.h1, page.main, page.images_without_alt), (1, 1, 0))
                self.assertEqual(len(page.ids), len(set(page.ids)))
            prefix = "read/" + WORK + "/"
            for name, page in pages.items():
                for link in page.links:
                    parts = urlsplit(link)
                    if parts.scheme or parts.netloc:
                        continue
                    relative = unquote(parts.path)
                    target = posixpath.normpath(posixpath.join(posixpath.dirname(name), relative)) if relative else name
                    if target.startswith(prefix):
                        self.assertTrue(target in pages, (name, link))
                        if parts.fragment and not parts.query:
                            self.assertIn(unquote(parts.fragment), pages[target].ids, (name, link))
            msii_pdf = reader.primary_pdf(WORK)
            self.assertIsNotNone(msii_pdf)
            self.assertEqual(hashlib.sha256((output / msii_pdf["file_url"]).read_bytes()).hexdigest(),
                             "0397f4d4d91533751a06f4ee112b93318bf27c4253f658d486903a03c851340a")

    def test_changed_manuscript_source_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "source differs"):
            source_specs(lambda path: (REPOSITORY / path).read_bytes() + b"\n" if path == MAIN else (REPOSITORY / path).read_bytes())
