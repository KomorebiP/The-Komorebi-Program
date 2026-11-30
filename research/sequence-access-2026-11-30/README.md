# SUI-01: sequence access and integration

Author: Komorebi P.

This edition exposes 547,653 literal archived %F lines on 193,545 labels from the recovered Stage22 database and connects them to the existing sequence workspace. It adds no new formula census, coverage admission or mathematical theorem. The accepted coverage remains 89,624 / 401,918 labels; source identities remain CONDITIONAL. The billion-scale inventories count scoped ordered endpoint predicates, not materialized formula rows.

The workspace now supports archive A-number lookup and cancellable full text search, paginated results, exact literal record downloads, a typed 12-record working set, source/download access, stable sharing, and awaited notebook restoration. Selected integer windows retain their indices and source citations in comparisons. Citations do not authenticate user-imported values or upgrade finite comparison certificates into model identities.

The reader projection preserves names, physical formula line numbers, literal bodies, lexical masks, both offsets and parser status. Both offsets use canonical decimal strings or null. Terms, comments, programs and complete raw .seq files are not reconstructed. Per-label SHA256/git_blob provenance is in data/archive/provenance.jsonl.gz in the downloadable edition.

Offline: `python src/query_archive.py A000045` or `python src/query_archive.py binomial --limit 50`. This needs only Python's standard library. The query verifies shard gzip and decoded hashes before reading. It never evaluates formula text.

Run portable UI/state tests from the extracted packet: `node --test tests/test_sequence_access_core.mjs tests/test_sequence_access_comparison.mjs` (Node 24). Browser integration tests need the maintained repository's generated site and installed Playwright/browser; no dependency download is performed by these scripts.

Full source replay requires the exact original recovered database and recovery receipt, which are deliberately not duplicated in this smaller packet: `python src/build_archive.py --root ORIGINAL_WORKSPACE --output NEW_EMPTY_DIRECTORY`. Independently compare: `python src/check_archive.py --database DATABASE --archive data/archive --output results/recheck.json`.

Production keeps a small manifest on Pages and fetches immutable GitHub source shards at the build's 40-hex revision. The browser verifies gzip and decoded byte lengths/SHA256, applies resource caps, and reports incomplete searches on cancellation or failure. No mutable-main fallback is used. Local/CI previews can copy the same shards locally. Source downloads and all original editions remain available.
