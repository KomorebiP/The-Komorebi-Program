# Sequence coverage publication

Author: Komorebi P.

The maintained reader module is `tools/sequence_coverage.py`; its source edition
is `research/sequence-coverage-2026-11-28/`. The frozen packet is authenticated
by its `MANIFEST_SHA256.json`. Keep its exact bytes. Publish a new edition for
later research rather than overwriting this one.

The accepted union has 89,491 distinct labels in the fixed 401,918 population:
88,646 inherited baseline labels, 128 preserved prior admissions and 717 new
admissions. The 845 admissions have conditional source identities. The curated
sequence library has a different scope; its record counts are not changed by
this coverage count.

The reader route is `sequence-coverage.html`, linked from the homepage, lookup
navigation and sequence library. It includes the entire 845-record static
catalogue, progressive search, family/cohort filters, full-union membership,
proofs, exact source downloads and a deterministic portable audit ZIP. Browser
term values are strings to preserve arbitrary-size integers. The ZIP supports
accepted-record checks; full discovery needs separately hash-pinned inputs.

Run relevant checks with:

    python -B -m unittest discover -s tools -p 'test_sequence_coverage.py' -v
    python -B tools/sequence_coverage.py --preview /path/to/preview

The independent arithmetic audit requires the explicitly recorded SymPy
version and is already preserved in the research edition. No dependency is
silently installed by the reader builder. Full reader CI checks links and
downloads before publication. The deployed `build-info.json` carries the
coverage summary and archive hash together with the collection revision.
