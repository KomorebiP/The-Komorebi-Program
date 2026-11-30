# Gaps and limits

Author: Komorebi P.

- Lexical tags overlap and may miss or overmatch mathematical notation. Their counts are source-line counts, not disjoint formula totals or theorem counts.
- Full-corpus text/tag scans read roughly 19.6 MiB. Text and tag filters do not avoid the first download of each selected range. Search/page state is in memory and is discarded on cancellation or a new query.
- Query matching uses literal words without case sensitivity; it is not regex, symbolic equivalence or a semantic mathematical search engine. The preview centers the first matching body word and is truncated; full literal text is available at the target line.
- Whole-corpus text searches are not automatically replayed on opening shared state; restored filters remain available for an explicit search. A-number lookup can rerun automatically.
- Only 193,545 labels have formula lines in this projection; source population and certified coverage are different sets. Original .seq records, programs, terms and complete database rows are not reconstructed.
- Saved comparison origin metadata remains citation-only. Independent P/Q window authentication and richer typed union workflows are still subsequent work.
- Browser deployment/CORS/hash availability and current main CI are verified separately from this frozen local snapshot. Initial test failures from a collapsed export control and transient notebook status expectation were corrected in the test harness; reports are retained locally. Sparse-checkout source fixtures were restored from exact Git bytes before unit checks.
