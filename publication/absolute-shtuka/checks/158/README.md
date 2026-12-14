# Komorebi P. · Research checkpoint 158

[Proofs and remaining tests](KERNEL.md) · [Exact controls](verify.py) · [Output](checks.json) · [Parent paper](https://github.com/KomorebiP/The-Komorebi-Program/tree/d91fb4fd98e2aa46817b7de7ec946b4d7e6a90fa/publication/absolute-shtuka)

We use the ordered interval on finite covers and the cyclic primitive and period conventions of working paper 0.11. The new arguments are local written mathematics. They have not been independently audited or formalized. The published monograph and its Lean code remain unchanged.

| Question | Status here |
|---|---|
| First path coefficient | Formula (1) for every prime power on the cyclotomic kernel |
| Weight three, odd primes | Agreement modulo each odd prime, with unit descent at this weight |
| Cyclic coefficients for 2m at most p−1 | Explicit character modulo p. Higher path identification remains open |
| Dyadic first tangent | Path formula (9) modulo eight in arbitrary length. Cyclic equality modulo eight remains open |
| Single abelian cover | Failure at sixteen on the whole cover subgroup |
| Next odd-prime step | Equation (10) at index two, with an explicit word showing why single winding counts are insufficient |
| Absolute recognition | Mixed arrow comparison, lattice and measured degree remain open |

## Replay

Use Python 3 with assertions enabled, from this directory.

~~~sh
python -B verify.py
python -B -c "import json, subprocess, sys, pathlib; assert json.loads(subprocess.check_output([sys.executable, '-B', 'verify.py'])) == json.loads(pathlib.Path('checks.json').read_text())"
~~~

The checks use only the standard library. They test 33 pairs over six primes beyond three, the ternary cutoff and cyclotomic remainder, 4,096 scalar matrix pairs modulo eight, and two word obstructions. No finite check identifies a Galois character by itself. The script does not compute the actual two geometric probes.

The file PARENT.sha256 pins the main input sources relative to the publication directory. The complete stage 157 manifest was verified before packaging this checkpoint. SHA256SUMS covers the local files. For continuation preserve the proof inputs, check (10) against the five-mark boundary equations and compare the second Witt digit after dividing the even dyadic shear by two.
