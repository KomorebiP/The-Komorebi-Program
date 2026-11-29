## 7. Certificates and reproduction

### 7.1. How a finite certificate proves an all-index assertion

The written proofs supply the uniform annihilators and their start indices.
Finite determinant values alone would not supply those conclusions.
For clarity, the algebraic bridge used by the generating-function
certificates is recorded here.

**Certificate lemma.** Suppose a sequence satisfies a monic recurrence
\(A(S)W_N=0\) of order \(r\) for every \(N\ge1\). Set
\[
 \begin{aligned}
 G(z)&=\sum_{N\ge0}W_Nz^N,\\
 D(z)&=z^rA(z^{-1}),\\
 H(z)&=[D(z)G(z)]_{\le r}.
 \end{aligned}                                                    \tag{E2}
\]
Then \(D(0)=1\) and \(G=H/D\). The numerator \(H\) is determined by
\(W_0,\ldots,W_r\). If proposed polynomials \(U,V\), with \(V(0)=1\),
satisfy \(UD=HV\), then \(G=U/V\). If they are coprime, its reduced
denominator has degree \(\deg V\), which is exactly the minimal eventual
scalar constant-coefficient recurrence order.

**Proof.** The coefficient of \(z^{N+r}\) in \(DG\) is the stated
recurrence residual. Thus every coefficient above degree \(r\) vanishes,
which proves (E2) and the cross-multiplication assertion. If a monic
recurrence of order \(d\) holds eventually, multiplication of \(G\) by
its reversed polynomial yields a polynomial. Coprimality of \(U,V\) forces
\(V\) to divide that reversed polynomial, so \(d\ge\deg V\).
Conversely, multiplication by \(V\) gives an eventual recurrence of order
\(\deg V\). This proves equality, including order zero.

The modular witnesses in the source package establish coprimality after
clearing rational denominators. They retain both polynomial degrees and
verify a Bezout identity equal to one modulo the stated prime. A nonconstant
common factor over the rationals would retain a nonconstant common factor
under that degree-preserving reduction, contradicting the identity. This
supplies an exact lower bound, rather than an inference from a fitted list.

### 7.2. Portable replay

Extract the current sequence-formula source ZIP into a fresh directory.
Python 3.10+ and its standard library suffice for the mathematical replay:

```sh
python -B tools/verify_sequence_hankel.py --output hankel-checks
```

The command runs the six retained replayers supporting the uniform bounds and mixed-family classification: the
quadratic order-63 sample, the mixed order-112 sample, the sharp uniform
quadratic theorem, the uniform mixed theorem, the complete boundary table,
and the complete nonzero rule. It checks the component outputs and writes a
combined receipt. The original certificates are proposed coefficient lists;
the replayers reconstruct and verify their identities.

The N replay includes 45 degree-complete characteristic nodes, eight exact
Bezout leaves, ten reduced generating-function certificates, confluence
regressions, and 2,732 direct defining determinant comparisons. The written
collision and confluence arguments provide universal coverage. Some general
quartics in the confluence regressions lie outside the mixed family; those
checks do not assert that every regression order occurs in that family.

For an individual normalized parameter, use, for example:

```sh
python -B tools/sequence_hankel_orders.py --coefficients verification/sequence-library/hankel-compression/interior-coefficients.json --t 1 --q 1
```

This returns minimal eventual order 98. For a negative fractional argument,
use the equals form, for example `--q=-16/9`. The browser engine can be
compared with the Python engine using the optional Node.js 24 checks:

```sh
python -B -m unittest discover -s tools -p test_sequence_hankel_orders.py -v
node --test tools/test_sequence_hankel_orders.mjs
```

The quadratic decision rule has a separate standard-library replay:

```sh
python -B tools/verify_sequence_quadratic_orders.py --output quadratic-checks.json
```

For an individual quadratic weight, run:

```sh
python -B tools/sequence_quadratic_orders.py --a 0 --b 3 --c 2
```

This returns minimal order 15. Rational coefficients are accepted; use the
equals form for negative fractions, such as `--b=-1/3`.

The PDF, standalone HTML and online paper share one manuscript. The source
package includes its assembly record, proof inputs and reproduction tools.

## 8. Scope and review

Theorems M and N determine the minimal order throughout the mixed linear
family. Theorem L gives its sharp uniform bound of 112. For quadratic weights
with the identity operator, Theorem K gives the sharp uniform bound of 63,
and Theorem O determines the minimal order at every parameter. Its closed
table covers the entire zero-constant-term boundary.

A shorter root-and-collision classification for quadratic weights with both
the constant and quadratic coefficients nonzero remains open, as do
higher-degree weights and higher-order mixed operators.

The mathematical review consists of project self-review. The computation
receipts state their finite ranges and reproducible checks. Independent
mathematical review, historical novelty and Lean formalization are unassessed.
