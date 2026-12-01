#!/usr/bin/env python3
"""Author: Komorebi P. Check rendered contents and result-index destinations."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import pymupdf as fitz

def footer(page):
    return ''.join(page.get_textbox(fitz.Rect(490, 735, 565, 765)).split())

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('pdf', type=Path)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args(); doc = fitz.open(args.pdf)
    toc = []
    for physical in [5, 6, 7]:
        page = doc[physical-1]
        for link in page.get_links():
            target = link.get('page', -1); assert 0 <= target < len(doc), link
            rect = link['from']
            printed = ''.join(page.get_textbox(fitz.Rect(510, rect.y0-2, 565, rect.y1+2)).split())
            expected = doc[target].get_label()
            assert printed == expected == footer(doc[target]), (physical, printed, expected, link)
            toc.append({'contents_page':physical,'destination_page':target+1,
                        'printed_folio':printed,'destination':link.get('nameddest')})
    assert len(toc) == 91 and len(doc.get_toc()) == 91
    index = []
    for physical in [len(doc)-1, len(doc)]:
        page = doc[physical-1]; links = sorted(page.get_links(), key=lambda x:(round(x['from'].y0,1),x['from'].x0))
        assert len(links) % 2 == 0
        for left, right in zip(links[::2], links[1::2]):
            assert abs(left['from'].y0-right['from'].y0) < .5
            assert left['page'] == right['page']
            target = left['page']; assert 0 <= target < len(doc)
            a = left['from']; b = right['from']
            number = ''.join(page.get_textbox(a+(-1,-1,1,1)).split())
            printed = ''.join(page.get_textbox(b+(-1,-1,1,1)).split())
            assert printed == doc[target].get_label() == footer(doc[target]), (number, printed, target)
            text = re.sub(r'\s+', '', doc[target].get_text())
            assert 'Proposition'+number in text, (number,target)
            for link in [left,right]:
                point = link.get('to')
                if point is not None:
                    assert 0 <= point.x <= doc[target].rect.width and 0 <= point.y <= doc[target].rect.height
            index.append({'number':number,'index_page':physical,'destination_page':target+1,
                          'printed_folio':printed,'identifier_target':left.get('nameddest'),
                          'page_target':right.get('nameddest')})
    assert len(index) == 49
    result = {'status':'passed','pdf_sha256':hashlib.sha256(args.pdf.read_bytes()).hexdigest(),
              'physical_pages':len(doc),'contents_links':91,'outline_entries':91,
              'index_rows':49,'index_links':98,'mismatches':[],
              'contents':toc,'index':index,
              'scope':'Every contents/index displayed folio agrees with the resolved destination, native label and actual printed footer. Each index result identifier occurs at its destination. Named-destination coordinates are also within page bounds.'}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['status','physical_pages','contents_links','index_rows','index_links','mismatches']}))

if __name__ == '__main__': main()
