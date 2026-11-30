# Exact scope and evidence

Author: Komorebi P.

The new finite assertion is a source projection, not a theorem about the meaning of archived formulas. Let D be the SQLite byte string with SHA256 90a2d5253b0a4e7992675b3959fc1c7c7a4e8bec4f995facd94cb0487859a532. For each row (id,line,body,notation_mask) in D.formula, the accepted v2 reader contains exactly one equal tuple, grouped with D.sequence's name, parse_status and two offsets. The grouping is ordered by id and physical line. Integer offsets map injectively to canonical decimal strings; a SQL NULL second offset maps to JSON null.

Evidence: COMPUTATIONAL complete independent comparison of all 547,653 formula tuples and 193,545 formula-bearing labels, exhaustion of each ordered source cursor, fixed aggregate counts, and byte hashes of all 41 shards. Every source field in that declared projection was compared against SQLite opened mode=ro/query_only. This is a finite exhaustive delivery check; it does not establish formula validity, source identity, novelty or universal software correctness.

Integrity chain: a maintained page pins its reader-manifest hash; that manifest names an exact repository revision and pins gzip and decoded shard hashes. The database hash plus (id,line) binds each literal line to the recovered database. Network/decompression/hash errors do not produce mathematical negative results. Lexical masks overlap and parser status means parser success only.

The predecessor mathematical proofs, cohort counts, model hash, ring assumptions, offsets and evidence grades are unchanged. No Lean verification, new source-bound identity or coverage expansion is claimed. Comparison-origin metadata is a source citation only; existing certificates replay finite integers without authenticating the cited model.
