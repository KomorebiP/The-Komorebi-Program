# Remaining gaps

- Archived formula text is not an evaluator or an independently proved OEIS identity. Attribution/continuation lines remain literal records. The raw corpus and interactive representations retain separate units.
- The full database has 401,918 sequence labels; this projection contains only its 193,545 formula-bearing labels. Existing discovery's 44,907 typed locations and coverage's 89,624 accepted labels are different overlapping populations.
- Browser archive access requires WebCrypto, gzip streams and access to the immutable GitHub data host. Explicit complete packet and range downloads provide offline/no-JavaScript access. Full text scans load about 19.6 MiB and are capped at three minutes; cancelled/failed scans are incomplete.
- Working sets hold 12 typed records; plots hold four finite integer windows. Saved origin metadata is citation-only. It is not an independently authenticated P/Q replay certificate.
- The original 255,770,624-byte SQLite database and original OEIS archive are retained locally with exact hashes and are required to regenerate the projection from source; they are not duplicated in the download packet.
- Initial v1 projection used JSON numeric offsets. JavaScript rounded A202955. It was rejected, preserved locally, and replaced by v2 decimal-string/null offsets. No v1 reader shard is published as accepted data.
- The existing Windows-only comparison-checker test used URL.pathname and produced a C:\C:\ path. Its independent portable counterpart uses fileURLToPath and checks both acceptance and corrupted-integer rejection. This is a test-path issue, not a certificate arithmetic failure.
