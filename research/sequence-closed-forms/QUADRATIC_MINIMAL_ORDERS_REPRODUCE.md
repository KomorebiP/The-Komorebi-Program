# Reproduce the quadratic-order extension

Python 3.10+ and its standard library suffice for the classifier and default
replay. This local phase uses `quadratic_orders.py` and
`verify_quadratic_orders.py`; the publication uses the corresponding
`tools/sequence_quadratic_orders.py` and
`tools/verify_sequence_quadratic_orders.py` names.

```sh
python -B tools/sequence_quadratic_orders.py --a 0 --b 3 --c 2 --output order.json
python -B tools/verify_sequence_quadratic_orders.py --output quadratic-checks/result.json
```

The first command returns order 15. Other checks are (0,0,1)->7,
(0,1,0)->3, (0,1,1)->21 and (1,1,1)->63. Use `--b=-1/3` or the equals form
for other negative fractional arguments. The result includes the reduced GF
for the integer-normalized sequence, the exact monic recurrence for the
original rational parameters, its start index and all cancellation factors.

The optional `--audit-sympy` replay additionally recomputes 97 full-degree
gcds using SymPy. The recorded research run used Python 3.12.14 and SymPy
1.14.0, completed normally in about 24 seconds, and passed manifest validation.
It checked 97 integer triples, four rational triples, 1111 independent full
matrix determinants through size ten, and 4569 recurrence residuals using
80 defining terms per integer triple. The candidate input and that run's
before/after hashes remain fixed in the local phase record.

The audit does not infer a recurrence from a fitted prefix. Theorem K proves
the uniform recurrence and (O1)-(O2) prove the GF reduction and minimality.
The written algebraic confluence argument covers the entire a=0 boundary.
Independent mathematical review, historical novelty and Lean are unassessed.
