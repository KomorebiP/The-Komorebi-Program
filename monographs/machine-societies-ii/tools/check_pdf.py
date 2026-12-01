#!/usr/bin/env python3
"""Check PDF identity, structure, font embedding and page text bounds."""
import argparse
import hashlib
import io
import json
from pathlib import Path

import pymupdf as pdf


def check(path):
    with pdf.open(path) as doc:
        if doc.metadata["author"] != "Komorebi P." or "revision 1.0.2" not in doc.metadata["subject"]:
            raise ValueError("Unexpected PDF author or edition")
        if doc.embfile_count() or doc.get_xml_metadata() or doc.is_encrypted:
            raise ValueError("Unexpected attachments, XML metadata or encryption")
        if len(doc) != 138 or len(doc.get_toc()) != 91:
            raise ValueError("Unexpected page or outline count")
        fonts = {}
        urls = set()
        issues = []
        for page in doc:
            if (page.rect.width, page.rect.height) != (612, 792):
                issues.append((page.number + 1, "page size"))
            text = page.get_text()
            if not text.strip() or any(ch in text for ch in ("\x00", "\ufffd", "??")):
                issues.append((page.number + 1, "blank page or bad text marker"))
            for word in page.get_text("words"):
                bounds = pdf.Rect(*word[:4])
                if not (page.rect + (-0.5, -0.5, 0.5, 0.5)).contains(bounds):
                    issues.append((page.number + 1, "word outside page", word[4]))
            for font in page.get_fonts():
                if font[0] not in fonts:
                    fonts[font[0]] = (font[3], bool(doc.extract_font(font[0])[3]))
            for link in page.get_links():
                if "uri" in link and link["uri"].startswith("https://"):
                    urls.add(link["uri"])
                elif link.get("page", -1) not in range(len(doc)):
                    issues.append((page.number + 1, "invalid internal or external link", link.get("kind")))
        if issues or not all(embedded for _, embedded in fonts.values()):
            raise ValueError((issues, fonts))
        if not any("∖" in page.get_text() for page in doc):
            raise ValueError("Set-difference glyph missing from extracted math")
        return {
            "file": path.name, "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "pages": len(doc), "bookmarks": len(doc.get_toc()), "metadata": doc.metadata,
            "font_resources": sorted(set(name for name, _ in fonts.values())),
            "font_resources_all_embedded": True, "external_urls": sorted(urls),
            "page_bounds_and_text_faults": issues,
        }


def render(path, output):
    from PIL import Image, ImageDraw

    output.mkdir(parents=True, exist_ok=False)
    with pdf.open(path) as doc:
        for start in range(0, len(doc), 24):
            sheet = Image.new("RGB", (1440, 1352), "#d8d8d8")
            draw = ImageDraw.Draw(sheet)
            for index in range(start, min(start + 24, len(doc))):
                page = doc[index]
                pix = page.get_pixmap(dpi=110)
                pix.save(output / f"page-{index+1:03}.png")
                thumb = Image.open(io.BytesIO(pix.tobytes("png"))).convert("RGB")
                thumb.thumbnail((220, 310))
                pos = index - start
                x, y = 15 + pos % 6 * 240, 8 + pos // 6 * 338
                sheet.paste(thumb, (x, y + 19))
                draw.text((x, y), str(index + 1), fill="black")
            sheet.save(output / f"sheet-{start//24+1}.jpg", quality=92)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("--render", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.pdf), indent=2))
    if args.render:
        render(args.pdf, args.render)
