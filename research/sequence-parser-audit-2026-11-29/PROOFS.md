# KPA-01: independent source parsing audit

Author: Komorebi P.

This edition audits the 133 frozen KCE-03 source declarations. It adds no
OEIS labels, formula records or transfer pairs. Source identity stays CONDITIONAL.
The parser implementation is separate; review is by the same agent, without
Lean or an independent human referee.

## KPA01-L01: closed constant substitution (EXACT)

Let E be a finite expression built from rational literals, the integer variable
n, a symbol r that occurs in E, arithmetic operations and the listed functions.
Interpret operations as the same strict partial real functions on both sides.
Let R be an expression with no free variables. At each integer n at which all original
operations are defined, interpreting r as the value of R gives the same result
as substituting a fresh copy of the tree R at every free occurrence of r in E.
The substituted expression has exactly the corresponding domain obligations.

Proof: structural induction on E. Literals and n are unchanged; the symbol r
is replaced by R. Each internal operation receives the same ordered arguments
by induction. Its definedness conditions and result therefore coincide. This
includes division, powers and principal square roots; no cancellation or
algebraic normalization is used. There are no binders in this grammar, so a
closed replacement cannot capture n or introduce an unbound symbol. The alias
is case-sensitive and cannot be used as a function name. The audit does not
replace the separate all-index KCE-03 guard proof.

## Declared source language

The independent parser uses a character scanner and recursive descent. It
does not import the producer lexer, parser, source preprocessor, normalizer or
guard functions. Function names are case-insensitive for sqrt, floor, ceil,
ceiling, Fibonacci/fib, binomial/binom and factorial. Their arities are fixed.
The only free expression variable is lower-case n. An optional single closed
constant alias is expanded structurally, with its spelling retained.

Precedence, strongest first: parenthesized expressions and function calls;
postfix factorial; right-associated power (^ or **); unary + and -;
left-associated multiplication, division, remainder and implicit multiplication;
left-associated addition and subtraction. In particular -2^2 means -(2^2),
2^3^2 means 2^(3^2), and 2/3n means (2/3)*n in this declared language. This is
a scoped convention, not a claim that every informal OEIS writer follows it.
Decimal literals are exact rationals, not binary floating-point numbers.

A declaration begins a(n)=. Its optional suffix is one constant alias and/or
a literal lower bound n>=b or n>b, using the archived nonnegative integer
offset o. A strict bound means b+1; the resulting lower bound must be <=o.
The full source is consumed. A terminal full stop, literal (End), and a
top-level attribution beginning with a spaced minus and an underscored author
are recorded as metadata. No other trailing prose is silently discarded.
Source text spans count Unicode characters; these are not OEIS index offsets.

The parser rejects unknown functions/symbols, alias chains, variable aliases,
function aliases, malformed or repeated suffixes and uncertain declarations.
Surrounding explicit Start/End and loose uncertainty headers are scanned by a
separate implementation. This is a bounded grammar with caps: 4096 source
characters, 512 tokens, 256 literal characters and recursive depth 40.
Resource rejection is not an impossibility theorem.

## Implementation evidence boundary

Exact tree equality against each frozen source AST is a finite assertion over
all 133 retained declarations. An independently implemented arithmetic checker
then evaluates the newly parsed tree at all 7001 archived positions and checks
the old normalized model by 9446 signed-square inequalities. These checks do
not prove all-index source identity or universal correctness of every parser
input. Synthetic differential cases compare two implementations; hard-coded
precedence cases and negative controls supply separate semantic benchmarks.
Producer code is loaded only by the differential harness, never by the new
parser or arithmetic checker. All copied predecessor bytes retain their hashes.

## Preserved legacy failure control (FAILED outside the accepted record set)

The frozen producer treats the literal token END as its internal end sentinel.
For example, a(n)=floor(sqrt(n)) END + 1 is accepted with the same tree as
a(n)=floor(sqrt(n)). Three malformed tails reproduce this single defect class.
The independent scanner uses an end marker forbidden in source input and rejects
all three controls. None of the 133 accepted declarations has this defect:
their entire mathematical text was independently consumed and their trees agree.
The old packet is retained exactly. Future admissions must pass the separate
source gate; a general claim that the frozen parser always consumes input is
refuted by these controls. This finding does not retract an accepted label.
