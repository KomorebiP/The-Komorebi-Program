# Declared finite assertion and evidence

Author: Komorebi P.

Let D be the fixed SQLite byte string pinned in INPUT_SHA256.json. For each of the 38 cases in results/reader-query-keys.json, define a query by its A-number constraint (when present), A-number range, optional single notation bit, chosen archived name/body field and case-insensitive literal words. The result consists of physical (id,line) keys in source order. All filters are intersected; an exact A-number replaces the text-word predicate but retains tag and range constraints. Multiple query words may match across the archived name and one body in the combined-field view.

The reader enumeration used the production archiveMatch predicate on every authenticated source shard. An independently implemented Python cursor over D compared both result counts and SHA256 of ordered key streams for all 38 declared cases, exhausting all 547,653 rows. Increasing one claimed result count by one was rejected. This is COMPUTATIONAL exhaustive finite evidence for these cases, not a proof of universal implementation correctness or formula meaning.

The source manifest, gzip hashes and decoded hashes remain the SUI-01 values. The new worker stores at most two decoded ranges and a bounded Uint32 match index of at most 4,381,224 bytes; each index pair stores an exact source id and a within-record formula position. Paging retrieves only the ranges covering the displayed 50 matches and rechecks the predicate. The UI caps each search/page request at three minutes. Cancelled and failed scans cannot announce a complete result or offer later pages.

Saved physical line numbers are validated as bounded nonnegative integers and resolved against the authenticated record. A missing line fails visibly instead of selecting another line. Display pages contain at most 50 complete original bodies. The browser evidence covers a result past entry 50, focus, bounded source paging, working-set replacement, workspace JSON, notebook restoration, fragment links, field/tag/range search, contradictory constraints, cancellation, and widths 1280/390/320.

No new OEIS admission, algebraic identity, semantic transfer, compression theorem, novelty assertion or Lean kernel verification is made.
