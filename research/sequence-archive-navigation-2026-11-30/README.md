# SAN-01: archive search and physical-line navigation

Author: Komorebi P.

This compact source/UI delta adds independent name/body filters, 26 overlapping lexical tags, A-number ranges and download estimates. Matching results open and focus their exact physical source line, including beyond the first 50 entries. Links, workspace JSON, working sets and asynchronous notebooks retain line numbers and filters. Result pages reuse an authenticated completed search rather than repeating its scan.

This packet is an audit/source snapshot, not the complete website or a new mathematical formula catalogue. The predecessor SUI-01 packet supplies the unchanged 41 archived-data shards. The recovered SQLite database is required for independent source comparison and is not bundled.

With Node 24 and the SUI-01 data/archive folder available, run:

    node --test tests/test_search.mjs
    node src/verify_queries.mjs reader-new.json /path/to/SUI-01/data/archive

With Python 3.10+ standard library and the exact recovered database:

    python src/check_queries.py --reader reader-new.json --database /path/to/oeis_formula_catalogue.sqlite --output sqlite-new.json

Use fresh output names; accepted receipts are not overwritten. Browser checks require an already installed Playwright/browser and the built maintained site. No dependency or historical source download is performed by these scripts. The browser test is tests/test_search_browser.cjs BASE_URL OUTPUT_DIRECTORY. Website runtime snapshots are under website/assets; maintained integration is in the GitHub repository.

The archive's literal lines include attributions and continuations. Tags are parser-supplied lexical metadata, not proofs, disjoint classes or executable formulas. Source identities remain CONDITIONAL and certified coverage remains 89,624/401,918.
