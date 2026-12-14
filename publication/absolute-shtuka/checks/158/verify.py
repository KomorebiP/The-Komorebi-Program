"""Komorebi P. Exact finite controls for stage 158. Python standard library."""
import json
from math import comb


def c_table(p, J, V):
    C = [[0]*(V+1) for _ in range(J+1)]
    for v in range(1, V+1):
        if v % p:
            C[0][v] = pow(v, -1, p)
            for j in range(1, J+1):
                C[j][v] = -C[0][v] * sum(comb(v, k+1)*C[j-k][v]
                                         for k in range(1, j+1)) % p
    return C


def W(m, v):
    return comb(v+m, 2*m)+comb(v+m-1, 2*m)


def mul(a, b, p, n):
    c = [0]*(n+1)
    for i, x in enumerate(a[:n+1]):
        for j, y in enumerate(b[:n-i+1]):
            c[i+j] += x*y
    return [x % p for x in c]


def div(a, b, p, n):
    c = []
    for i in range(n+1):
        v = a[i] if i < len(a) else 0
        c.append((v-sum(c[i-j]*b[j] for j in range(1, min(i+1, len(b))))) *
                 pow(b[0], -1, p) % p)
    return c


def shell(p, m):
    # Direct Newton differences of the primitive with both signs included.
    J = 4 if p == 3 else 2  # j>=3 below p-1 contributes positive orders by periodicity
    D = lambda j: p*(1+j//(p-1))-1+2*m
    C = c_table(p, J, D(J))
    rows = []
    for j in range(J+1):
        row = [0]*(2*p+1)  # from -2p to 0
        a = [W(m, v)*C[j][v] % p for v in range(D(j)+1)]
        for k in range(D(j)+1):
            n = k+1-p*(j-1)
            if n >= 0 and a[0]:
                assert n <= 2*p
                for i in range(1, p):
                    f = [comb(i*k, j0) % p for j0 in range(n+1)]
                    d = [comb(i, j0) for j0 in range(1, i+1)]
                    for _ in range(k+1):
                        f = div(f, d, p, n)
                    for j0, x in enumerate(f):
                        row[2*p-n+j0] += (-1)**k*a[0]*x
            a = [(v-u) % p for u, v in zip(a, a[1:])]
        rows.append([x % p for x in row])
    return rows, [sum(q) % p for q in zip(*rows)]


def ratio(p, m):
    # Compare with the linearized cyclotomic unit ratio using full binomial coefficients.
    n = 2*p
    ans = [0]*(n+1)
    for a in range(1, p):
        h = [sum((-1)**(i+1)*(comb(p, i)//p)*comb(a*i, j) for i in range(1, p))
             for j in range(n+1)]
        den = [(-1)**p*comb(a, 1)] + [0]*(p-1) + [-comb(a, 2)] + [0]*(p-1) + [-comb(a, 3)]
        h = div(h, den, p, n)
        out = mul(h, [-1]+[0]*(p-1)+[-pow(2, -1, p)], p, n)
        ans = [(b+W(m, a)*v) % p for b, v in zip(ans, out)]
    return ans


def cyclo3():
    # Ascending coefficients in the Eisenstein basis, reduced modulo 27.
    polynomial = [(j == 0)+comb(9, j)+comb(18, j) for j in range(19)]
    def cube(g):
        return mul(mul(g, g, 27, 54), g, 27, 54)
    g = [1, 0, 0, 1, -1, -1, 0, 0, 1]
    delta = [0]+[comb(9, j) for j in range(1, 10)]
    f = mul(cube(delta), [0]*13+[1, 1, -1, -1], 27, 54)
    f[18] += 1
    err = [v+3*w for v, w in zip(f, cube(g))]
    while len(err) > 18:
        lead = err.pop()
        for j in range(18):
            err[len(err)-18+j] -= lead*polynomial[j]
    err = [v % 27 for v in err]
    assert err == [0]*10+[9, 0, 9, 18, 9, 0, 0, 9]
    return err


def prod(M, N, m):
    a, b, c, d = M
    e, f, g, h = N
    return tuple(x % m for x in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def shear(M, m):
    return M[1]*pow(M[0], -1, m) % m


def matrix_checks():
    # Exhaust the full first congruence group over Z/8 at a scalar argument.
    S = [(a, b, c, pow(a, -1, 8)*(1+b*c) % 8)
         for a in range(1, 8, 2) for b in range(0, 8, 2) for c in range(0, 8, 2)]
    for M in S:
        for N in S:
            assert shear(prod(M, N, 8), 8) == (shear(M, 8)+shear(N, 8)) % 8
    # z=1 witnesses failure at modulus 16.
    comm = (1, 0, 0, 1)
    for A in [(1, 2, 0, 1), (1, 0, 2, 1), (1, -2, 0, 1), (1, 0, -2, 1)]:
        comm = prod(comm, A, 16)
    assert shear(comm, 16) == 8
    return {'pairs_mod8': len(S)**2, 'commutator_mod16': comm, 'shear_mod16': 8}


def ordered_control():
    # Matrices with polynomial entries truncated after z^2, without modular reduction.
    def entry(a, b):
        return tuple(sum(a[k]*b[i-k] for k in range(i+1)) for i in range(3))
    def multiply(A, B):
        def dot(i, j):
            return tuple(x+y for x, y in zip(entry(A[2*i], B[j]), entry(A[2*i+1], B[2+j])))
        return [dot(i, j) for i in range(2) for j in range(2)]
    one, zero = (1, 0, 0), (0, 0, 0)
    x = lambda j: [one, (j, 0, 0), zero, one]
    y = lambda n: [one, zero, (0, n, 0), one]
    word = [(a, n) for i, j in [(1, 2), (-2, -1)]
            for a, n in [(i, 1), (j, 1), (i, -1), (j, -1)]]
    M = x(0)
    for j, n in word:
        for N in [x(j), y(n), x(-j)]:
            M = multiply(M, N)
    D = sum(n*m*i*j*(i-j) for k, (i, n) in enumerate(word) for j, m in word[k+1:])
    assert all(sum(n for j, n in word if j == a) == 0 for a, _ in word)
    assert M[0] == one and M[1] == (0, 0, D) and D == -8
    return dict(matrix=M, D=D, residual=12*D)


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    rows, total = shell(3, 1)
    assert total == [0, 1, 1, 2, 2, 0, 0]
    r = dict(pair_control=ordered_control(), rows3=rows, total3=total, certificate3=cyclo3(), matrix=matrix_checks())
    checks = {}
    for p in [5, 7, 11, 13, 17, 19]:
        for m in range(1, (p+1)//2):
            _, b = shell(p, m)
            assert b == ratio(p, m), (p, m, b, ratio(p, m))
            checks[f"{p},{m}"] = b
    r['odd_prime_examples'] = checks
    print(json.dumps(r, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()
