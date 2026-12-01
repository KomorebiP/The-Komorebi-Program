# GitHub release notes

## Machine Societies II · 1.0.2

Komorebi P., *Machine Societies II: Labor, Control, Discovery, and Exchange*. First edition 1.0, monograph revision 1.0.2, 30 November 2026.

This revision applies the independent audit corrections to the 49-proposition monograph. It retains the original proposition numbering, 15 parts, 14 appendices, four figures and established monograph design. Proposition A.1 has an explicit observation protocol. Proposition L.4 limits the duplicated-name effect to what its example establishes. The [changelog](CHANGELOG.md) describes the changes.

## Build and verify

Build with Python 3.10+, a local XeLaTeX-capable TeX tree with KOMA-Script and the packages loaded in `manuscript_v102/layout.tex`. Install P052, Nimbus Sans, Latin Modern Math and DejaVu Sans Mono. The four supplied vector PDFs suffice without figure regeneration.

```sh
python3 -X utf8 -B tools/verify_release.py
python3 -X utf8 -B manuscript_v102/build_pdf.py --output ../rebuilt.pdf
python3 -X utf8 -B tools/replay_exact.py --output ../exact-replay
```

The release build used Tectonic 0.17.0+20260731 with the font files specified in `layout.tex` under the source directory's `fonts/`. The fonts are available from the projects listed in [third-party notices](docs/THIRD_PARTY_NOTICES.md). Use the file names and face variants declared in the layout. To repeat the Tectonic build from that directory:

```sh
SOURCE_DATE_EPOCH=1795996800 tectonic -X compile --keep-logs --keep-intermediates manuscript.tex
```

On PowerShell, set `$env:SOURCE_DATE_EPOCH='1795996800'` before invoking Tectonic. Its package bundle may need an initial download. Rebuilt PDF bytes can vary with the engine, package bundle and font versions. `SHA256SUMS.txt` identifies the distributed PDF. [Build and numerical replay details](REPRODUCTION_REPORT.md)

## Scope

Open research includes a joint dynamic institution, endogenous learning and investment, decentralized bargaining with private types, heterogeneous populations and credible verification design. Beneficiaries, protected interests, authority and membership remain explicit institutional choices. [Research boundaries](manuscript_v10/GAPS.md)
