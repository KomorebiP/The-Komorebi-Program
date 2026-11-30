# SRB-01 literal codec

Author: Komorebi P.

Every distinct target is stored with its complete id, offset and literal integer
P/Q arrays, or is referenced by the same id in an explicitly provided source
dictionary. Its canonical compact UTF8 JSON SHA256 is verified. Repeating a task
repeats a reference, not the target data. The decoder returns the complete raw
model for each requested task, in task order. It neither looks up the reference
corpus nor uses an operator. This is the direct target representation baseline.

The byte comparison charges this proof, the complete literal codec source, the
serialized bundle and every explicitly preloaded source byte. Hash checks are
integrity checks under the recorded pins; they are not a new OEIS source proof.
