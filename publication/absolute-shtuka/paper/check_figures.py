"""Komorebi P. Check the inline figures in the distributed or rebuilt volume.
Requires PyMuPDF. These are production checks and finite tests of plotted data.
"""
import math
import re
import sys
from fractions import Fraction
from pathlib import Path
import pymupdf

ROOT = Path(__file__).resolve().parent


def read(key):
    return (ROOT / 'figures' / (key + '.tex')).read_text('utf8')


def check_examples():
    # Read the actual cells drawn, including their row and column locations.
    pascal = re.findall(r'\((\d+),(\d+)\) rectangle \+\+\(27,21\);[^\n]*?\{\$(\d+)\$\}', read('pascal-column'))
    assert sorted(tuple(map(int, r)) for r in pascal) == sorted(
        (18+29*j, 144-23*i, math.comb(j, i)) for j in range(6) for i in range(j+1))
    marked = re.findall(r'\\fill\[Kpine\] \((\d+),(\d+)\) rectangle \+\+\(25,19\);[^\n]*?\{\$-1\$\}', read('unit-residues'))
    primes = [2, 3, 5, 7, 11, 13]
    assert sorted(tuple(map(int, r)) for r in marked) == sorted(
        (35+28*j, 139-22*i) for i, p in enumerate(primes)
        for j in range(1, 13) if (2*j) % (p-1) == 0)
    cutoff = read('order-cut').split(r'\foreach \v/\y in {')[1].split('}')[0]
    assert sorted(map(int, (x.split('/')[0] for x in cutoff.split(',')))) == sorted(
        p**j for p in primes for j in range(1, 5) if p**j < 16)
    bars = re.findall(r'(\d+)/\d+/(\d+)/(\d+)', read('newton-block'))
    assert [tuple(map(int, r)) for r in bars] == [
        (b, 625-5**(5-b), 628-5**(5-b)) for b in range(2, 5)]
    ends = re.findall(r'\d+/\d+/\{(-?\d+(?:/\d+)?)\}', read('restored-eight'))
    assert list(map(Fraction, ends)) == [-24, -24+17, Fraction(-5, 2), Fraction(-5, 2)+17]
    print('Checked the plotted entries in five worked examples.')


def check_volume(file):
    with pymupdf.open(file) as book:
        names = book.resolve_names()
        targets = {k: v for k, v in names.items() if k.startswith('art.')}
        captions = {k: v for k, v in names.items() if re.fullmatch(r'figure\.\d+', k)}
        assert len(targets) == len(captions) == 76
        # Compare in PDF coordinates. A larger y coordinate lies higher on the page.
        sortkey = lambda dest: (dest['page'], -dest['to'][1])
        ordered = sorted(targets, key=lambda k: sortkey(targets[k]))
        refs = {k: [] for k in targets}
        fonts = set()
        count = 0
        for n, page in enumerate(book):
            assert not page.get_images(), n+1
            assert '??' not in page.get_text(), n+1
            fonts.update(font[0] for font in page.get_fonts())
            for link in page.get_links():
                count += 1
                if 'page' in link:
                    assert 0 <= link['page'] < len(book), n+1
                dest = link.get('nameddest', '')
                if dest.startswith('art.'):
                    assert targets[dest]['page'] == link['page']
                    refs[dest].append(n)
        for xref in fonts:
            assert book.extract_font(xref)[-1], xref
        distances = []
        for num, key in enumerate(ordered, 1):
            a, b = targets[key], captions['figure.' + str(num)]
            assert a['page'] == b['page'] and a['to'][1] > b['to'][1], key
            assert refs[key], key
            distances.append(min(abs(a['page'] - n) for n in refs[key]))
        assert max(distances) <= 1
        print(f'{len(book)} pages, {count} links, {len(fonts)} embedded font objects.')
        print(f'{len(ordered)} vector figures. Nearest reference on the same page for '
              f'{distances.count(0)}, on a facing or adjoining page for {distances.count(1)}.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled.')
    check_examples()
    check_volume(Path(sys.argv[1]) if len(sys.argv) > 1 else
                 ROOT.parent / 'Toward_an_Absolute_Shtuka_Illustrated.pdf')
