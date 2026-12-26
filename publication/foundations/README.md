# Foundational papers and books

Komorebi P. · Reading editions · 26 December 2026

[Browse the sixteen works](https://komorebip.github.io/The-Komorebi-Program/foundations.html) to open individual PDFs or download the complete reading and source archives. The searchable offline index covers 3,903 bookmarks across 4,550 pages. The collected volume overlaps with the standalone papers.

Paper I is the original reference edition. The other fifteen reading editions add typography, navigation and illustrative material. The original source records, mathematical scope and verification status remain in force. The site retains the original PDFs for historical citations.

## Reproduce the downloads

From the repository root, run the following command with Python 3.11 or later and a fresh output folder.

    python -c "import sys, pathlib; sys.path.insert(0,'tools'); from foundation_editions import assemble; assemble(pathlib.Path('.'),pathlib.Path('foundations-output'))"

The two ZIPs are written under `foundations-output/downloads`. Extract the source ZIP and follow its README to rebuild the editions or rerun the checks. The reader archive contains individual notices and licenses. The original [source revision](https://github.com/KomorebiP/The-Komorebi-Program/tree/d5f5222c534ad80e160497b584e3032b85194656) identifies the earlier releases.

The two input archives here are components of the source download. Assembly restores the original collected volume from the repository, checks the sources against the internal inventory, and pairs the offline index with the fifteen PDFs here and the unmodified Paper I in the source kit. Each reading PDF is verified against the edition manifest. The reader site exports the two complete ZIPs and the large collected PDF through its revision-specific GitHub release.
