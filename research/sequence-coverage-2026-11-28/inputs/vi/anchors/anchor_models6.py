"""Exact named-anchor evaluators for Expansion VI.

Author: Komorebi P.

The model is an all-index mathematical construction.  ResourceLimit denotes an
implementation budget failure, never a substitute sequence value.  No archived
terms enter this module, and no inherited evaluator is imported.
"""
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial, gcd, isqrt, lcm, prod


class ResourceLimit(RuntimeError):
    """The exact answer exceeds this implementation's configured work budget."""


MAX_OUTPUT_BITS = 200_000
MAX_WORK = 1_000_000


def configure_limits(*, max_output_bits=200_000, max_work=1_000_000):
    global MAX_OUTPUT_BITS, MAX_WORK
    if max_output_bits < 1 or max_work < 1:
        raise ValueError("positive implementation limits required")
    MAX_OUTPUT_BITS, MAX_WORK = int(max_output_bits), int(max_work)


def work(n):
    if n > MAX_WORK:
        raise ResourceLimit(f"requested work bound {n} exceeds {MAX_WORK}")


def bounded(x):
    if abs(x).bit_length() > MAX_OUTPUT_BITS:
        raise ResourceLimit(f"answer exceeds {MAX_OUTPUT_BITS} bits")
    return x


def power(b, e):
    if e < 0:
        raise ValueError("negative integer exponent")
    if b not in (-1, 0, 1) and e * (abs(b).bit_length() - 1) >= MAX_OUTPUT_BITS:
        raise ResourceLimit(f"power exceeds {MAX_OUTPUT_BITS} bits before allocation")
    return bounded(pow(b, e))


def multiply(a, b):
    if a and b and abs(a).bit_length() + abs(b).bit_length() - 1 > MAX_OUTPUT_BITS:
        raise ResourceLimit(f"product exceeds {MAX_OUTPUT_BITS} bits before allocation")
    return bounded(a*b)


def binomial(n, k):
    if not 0 <= k <= n:
        raise ValueError("binomial domain")
    k = min(k, n-k)
    if k == 0:
        return 1
    work(k)
    # C(n,k) >= floor(n/k)^k; symmetry ensures floor(n/k) >= 2.
    if k*((n//k).bit_length()-1) >= MAX_OUTPUT_BITS:
        raise ResourceLimit("binomial exceeds bit budget before allocation")
    return bounded(comb(n, k))


def product(xs):
    r = 1
    for x in xs:
        r = multiply(r, x)
    return r


@lru_cache(None)
def factors(n):
    if n < 1:
        raise ValueError("factorization requires n >= 1")
    f, p, tries = [], 2, 0
    while p*p <= n:
        tries += 1
        work(tries)
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            f.append((p, e))
        p = 3 if p == 2 else p+2
    if n > 1:
        f.append((n, 1))
    return tuple(f)


def isprime(n):
    return n >= 2 and factors(n) == ((n, 1),)


_PRIMES = [2]


def prime(k):
    if k < 1:
        raise ValueError("prime index must be positive")
    work(k)
    p = _PRIMES[-1] + 1
    while len(_PRIMES) < k:
        work(p)
        if all(p % q for q in _PRIMES if q*q <= p):
            _PRIMES.append(p)
        p += 1
    return _PRIMES[k-1]


def prime_index(p):
    work(p)
    while _PRIMES[-1] < p:
        prime(len(_PRIMES)+1)
    import bisect
    j = bisect.bisect_left(_PRIMES, p)
    if j == len(_PRIMES) or _PRIMES[j] != p:
        raise ValueError("not prime")
    return j+1


def prime_shift(n, step):
    return product(power(prime(prime_index(p)+step), e)
                   for p, e in factors(n) if prime_index(p)+step > 0)


def divisors(n):
    fs = factors(n)
    work(prod(e+1 for p, e in fs)*max(1, n.bit_length()//64))
    ds = [1]
    for p, e in fs:
        ds = [d*p**j for d in ds for j in range(e+1)]
    return sorted(ds)


def sigma(n):
    return product((power(p, e+1)-1)//(p-1) for p, e in factors(n))


def tau(n):
    return prod(e+1 for p, e in factors(n))


def rad(n):
    return prod(p for p, e in factors(n))


def mu(n):
    fs = factors(n)
    return 0 if any(e > 1 for p, e in fs) else (-1)**len(fs)


def digits(n, base=10):
    if n == 0:
        return [0]
    ds = []
    while n:
        n, r = divmod(n, base)
        ds.append(r)
    return ds


def reverse(n, base):
    r = 0
    while n:
        n, d = divmod(n, base)
        r = multiply(r, base)+d
    return r


def preserve_reverse(n, base):
    if n == 0:
        return 0
    z = 1
    while n % base == 0:
        n //= base
        z *= base
    return multiply(reverse(n, base), z)


def mixed_digits(n, mode):
    ds, k = [], 1
    while n:
        b = k+1 if mode == "factorial" else prime(k)
        n, d = divmod(n, b)
        ds.append(d)
        k += 1
    return ds


def safe_factorial(n):
    work(n)
    # n! >= floor(n/2)^(ceil(n/2)); reject before factorial allocation.
    if n >= 4 and (n//2).bit_length()-1 > 0:
        if ((n+1)//2)*((n//2).bit_length()-1) >= MAX_OUTPUT_BITS:
            raise ResourceLimit("factorial exceeds output bit budget before allocation")
    return bounded(factorial(n))


def decimal_length(n):
    if n == 0:
        return 1
    k, q = 0, 1
    while q <= n:
        q *= 10
        k += 1
    return k


@lru_cache(None)
def partition_prefix(n):
    work(n*n)
    p = [1]+[0]*n
    for k in range(1, n+1):
        for j in range(k, n+1):
            p[j] += p[j-k]
    return tuple(p)


@lru_cache(None)
def ordered_factorizations(n):
    if n == 0:
        return 0
    if n == 1:
        return 1
    return sum(ordered_factorizations(n//d) for d in divisors(n) if d > 1)


@lru_cache(None)
def stern_prime(n):
    if n == 0:
        return 1
    if n == 1:
        return 2
    if n % 2 == 0:
        return prime_shift(stern_prime(n//2), 1)
    return multiply(stern_prime(n//2), stern_prime(n//2+1))


@lru_cache(None)
def unary_permutation(n):
    path = []
    while n > 2:
        work(len(path)+1)
        if n % 2 == 0:
            path.append(0); n //= 2
        else:
            path.append(1); n = prime_shift(n, -1)
    out = n-1
    for bit in reversed(path): out = multiply(2, out)+bit
    return out


@lru_cache(None)
def factor_width(n):
    count = 0
    while n > 1:
        n = n//2 if n % 2 == 0 else prime_shift(n, -1)
        count += 1
        work(count)
    return count


@lru_cache(None)
def binary_gap_prime(n):
    if n == 0:
        return 1
    ds = digits(n, 2)
    one_positions = [i for i, d in enumerate(ds) if d]
    r = prime(len(one_positions))
    prev = -1
    for j, pos in enumerate(one_positions, 1):
        r = multiply(r, power(prime(j), pos-prev-1))
        prev = pos
    return r


def partition_conjugate(n):
    fs = [(prime_index(p), e) for p, e in factors(n)]
    # Column length is constant across each gap between occupied row lengths.
    remaining, previous, out = sum(e for i, e in fs), 0, 1
    for i, e in fs:
        out = multiply(out, power(prime(remaining), i-previous))
        remaining -= e
        previous = i
    return out


def prime_index_difference(n):
    ii = [prime_index(p) for p, e in factors(n) for _ in range(e)]
    if not ii:
        return 1
    if len(ii) == 1:
        return power(2, ii[0])
    exps = [ii[0]-1]+[ii[j]-ii[j-1] for j in range(1, len(ii))]
    exps[-1] += 1
    return product(power(prime(j+1), e) for j, e in enumerate(exps))


def min_prime_exponent_encoding(n):
    exps = sorted([prime_index(p) for p, e in factors(n) for _ in range(e)], reverse=True)
    return product(power(prime(j+1), e) for j, e in enumerate(exps))


def prime_bit_transpose(n):
    target = {}
    for p, e in factors(n):
        i = prime_index(p)-1
        # A single nonzero target exponent is at least 2^i, and its base >= 2.
        if i >= MAX_OUTPUT_BITS.bit_length():
            raise ResourceLimit("prime-bit transpose exceeds bit budget before shifting")
        weight = 1 << i
        for j, bit in enumerate(digits(e, 2), 1):
            if bit:
                target[j] = target.get(j, 0)+weight
    return product(power(prime(j), e) for j, e in sorted(target.items()))


def inverse_gray(n):
    ans = 0
    while n:
        ans ^= n
        n >>= 1
    return ans


def blue_code(n):
    work(n.bit_length()**2//64)
    ans = 0
    for b in reversed(digits(n, 2)):
        ans ^= ans << 1
        ans ^= b
    return bounded(ans)


def factorial_flip(n):
    r, weight = 0, 1
    for k, d in enumerate(mixed_digits(n, "factorial"), 2):
        if d:
            r += (k-d)*weight
        weight *= k
    return r


def factorial_floor(n):
    if n == 0:
        return 0
    k, f = 1, 1
    while f*(k+1) <= n:
        k += 1
        f *= k
    return k


def pell_period(n):
    a0 = isqrt(n)
    if a0*a0 == n:
        return 0
    m, d, a, count, seen = 0, 1, a0, 0, {}
    while True:
        work((count+1)*max(1, n.bit_length()//64))
        if (m, d) in seen:
            return count-seen[m, d]
        seen[m, d] = count
        m = d*a-m
        d = (n-m*m)//d
        a = (a0+m)//d
        count += 1
        work(count)


def fib_mod_stat(n, period):
    u, v = 0, 1 % n
    for k in range(1, n*n+2):
        work(k)
        u, v = v, (u+v) % n
        if (u == 0 and (not period or v == 1 % n)):
            return k
    raise AssertionError("invertible finite-state Fibonacci orbit did not return")


def binary_balanced(n):
    if n == 0:
        return True
    bal = 0
    for b in reversed(digits(n, 2)):
        bal += 1 if b else -1
        if bal < 0:
            return False
    return bal == 0


def predicate(mode, k):
    if mode == "nonprime_zero":
        return not isprime(k)
    if mode == "odd_nonprime":
        return k % 2 == 1 and not isprime(k)
    if mode == "odd_composite":
        return k > 1 and k % 2 == 1 and not isprime(k)
    if mode == "palindrome":
        return reverse(k, 10) == k
    if mode == "exp_odd":
        return all(e % 2 for p, e in factors(k))
    if mode == "cubefull":
        return all(e >= 3 for p, e in factors(k))
    if mode == "fourthfree":
        return all(e < 4 for p, e in factors(k))
    if mode == "abundant":
        return sigma(k) > 2*k
    if mode == "nonprimepower":
        return len(factors(k)) >= 2
    if mode == "proper_primepower":
        return k == 1 or (len(factors(k)) == 1 and factors(k)[0][1] >= 2)
    if mode == "prime_4_1":
        return k % 4 == 1 and isprime(k)
    if mode == "prime_4_3":
        return k % 4 == 3 and isprime(k)
    if mode == "balanced":
        return binary_balanced(k)
    raise ValueError(mode)


_ENUMS = {}


def enumeration(mode, rank, start):
    if rank < 1:
        raise ValueError("positive enumeration rank required")
    work(rank)
    seq = _ENUMS.setdefault((mode, start), [])
    k = seq[-1]+1 if seq else start
    while len(seq) < rank:
        work(k)
        if predicate(mode, k): seq.append(k)
        k += 1
    return seq[rank-1]


def value(model, n):
    """Return the exact term, or raise ResourceLimit before excessive work/output."""
    if model.get("type") != "named_anchor_v6":
        raise ValueError("unsupported model type")
    if not isinstance(n, int) or isinstance(n, bool) or n < model["offset"]:
        raise ValueError("index outside model domain")
    if n.bit_length() > MAX_OUTPUT_BITS:
        raise ResourceLimit("input exceeds implementation bit budget")
    op = model["op"]
    b = model.get("base", 10)
    if op in {"ordered_factors", "stern_prime", "prime_minus_one_product", "chernoff",
              "hyperfactorial", "binomial_row_product", "left_factorial", "triple_factorial",
              "mertens", "two_squares", "three_squares"}:
        work(n)
    if op == "binary_length": return max(1, n.bit_length())
    if op == "reverse": return reverse(n, b)
    if op == "first_digit": return digits(n, b)[-1]
    if op == "inverse_gray": return inverse_gray(n)
    if op == "self_power": return power(n, n)
    if op == "floor_log2": return n.bit_length()-1
    if op == "ceil_log2": return (n-1).bit_length()
    if op == "factorial_flip": return factorial_flip(n)
    if op == "blue_code": return blue_code(n)
    if op == "sum_halves": return 2*n-n.bit_count()
    if op == "prime_shift_half": return (prime_shift(n, 1)+1)//2
    if op == "prime_bit_transpose": return prime_bit_transpose(n)
    if op == "partition_conjugate": return partition_conjugate(n)
    if op == "binary_gap_prime": return binary_gap_prime(n)
    if op == "preserve_reverse": return preserve_reverse(n, b)
    if op == "scaled_preserve_reverse":
        k = model["scale"]
        r = preserve_reverse(k*n, b)
        if r % k: raise AssertionError("proved divisibility failed")
        return r//k
    if op == "below_msb_reverse":
        lead = 1 << (n.bit_length()-1)
        k = n.bit_length()-1
        r, q = 0, n-lead
        for _ in range(k): r, q = 2*r+(q % 2), q//2
        return lead+r
    if op == "digit_product": return prod(digits(n, b))
    if op == "digit_power_sum": return sum(d**model["power"] for d in digits(n, b))
    if op == "digit_count":
        if n == 0 and model.get("zero_empty"): return 0
        return digits(n, b).count(model["digit"])
    if op == "max_digit": return max(digits(n, b))
    if op == "base_written_decimal":
        ds = digits(n, b)
        power(10, len(ds)-1)  # Output-size precheck before the Horner accumulation.
        out = 0
        for d in reversed(ds): out = multiply(out, 10)+d
        return out
    if op == "factorial_digit_count": return digits(safe_factorial(n), b).count(model["digit"])
    if op == "factorial_length": return decimal_length(safe_factorial(n))
    if op == "binary_one_runs": return (n & ~(n >> 1)).bit_count()
    if op == "binary_weighted_positions": return sum(j+1 for j, d in enumerate(digits(n, 2)) if d)
    if op == "factorial_digit_sum": return sum(mixed_digits(n, "factorial"))
    if op == "primorial_digit_sum": return sum(mixed_digits(n, "primorial"))
    if op == "primorial_nonzero": return sum(d != 0 for d in mixed_digits(n, "primorial"))
    if op == "factorial_prime_exp":
        return product(power(prime(j+1), d) for j, d in enumerate(mixed_digits(n, "factorial")))
    if op == "prime_index_factorial_sum": return sum(e*safe_factorial(prime_index(p)) for p, e in factors(n))
    if op == "factorial_floor": return factorial_floor(n)
    if op == "valuation":
        k, q = 0, n
        while q % b == 0: k, q = k+1, q//b
        return k
    if op == "valuation_power":
        q, r = n, 1
        while q % b == 0: q, r = q//b, r*b
        return r
    if op == "remove_base":
        q = n
        while q % b == 0: q //= b
        return q
    if op == "mangoldt_exp": return factors(n)[0][0] if len(factors(n)) == 1 else 1
    if op == "arith_derivative_reduced": return sum(e*(rad(n)//p) for p, e in factors(n))
    if op == "stern_prime": return stern_prime(n)
    if op == "unary_permutation": return unary_permutation(n)
    if op == "factor_width": return factor_width(n)
    if op == "prime_index_difference": return prime_index_difference(n)
    if op == "min_prime_exponent_encoding": return min_prime_exponent_encoding(n)
    if op == "largest_prime_removed": return n//factors(n)[-1][0] if n > 1 else 1
    if op == "min_exponent": return min((e for p, e in factors(n)), default=0)
    if op == "first_exponent": return factors(n)[0][1] if n > 1 else 0
    if op == "last_exponent": return factors(n)[-1][1] if n > 1 else 0
    if op == "remove_lpf_power": return n//(factors(n)[0][0]**factors(n)[0][1]) if n > 1 else 1
    if op == "gcd_exponents": return gcd(*(e for p, e in factors(n)))
    if op == "largest_prime_power": return max((p**e for p, e in factors(n)), default=1)
    if op == "least_odd_prime": return min((p for p, e in factors(n) if p != 2), default=1)
    if op == "unitary_filter":
        pred = model["predicate"]
        return product(p**e for p, e in factors(n) if
                       (e % 2 == 0 if pred == "even" else e % 2 == 1 if pred == "odd" else
                        e < 3 if pred == "cubefree" else e >= 3))
    if op == "infinitary_sigma":
        return product(1+power(p, 1 << j) for p, e in factors(n) for j, d in enumerate(digits(e, 2)) if d)
    if op == "prime_exponent_char": return int(n > 0 and all(p > e for p, e in factors(n)))
    if op == "odd_squarefree_char": return int(n > 0 and n % 2 and all(e == 1 for p, e in factors(n)))
    if op == "semiprime_char": return int(sum(e for p, e in factors(n)) == 2)
    if op == "divisor_le_sqrt": return max(d for d in divisors(n) if d*d <= n)
    if op == "factor_pair_gap":
        d = max(d for d in divisors(n) if d*d <= n)
        return n//d-d
    if op == "factor_pair_sum":
        d = max(d for d in divisors(n) if d*d <= n)
        return n//d+d
    if op == "ordered_prime_factors":
        ee = [e for p, e in factors(n)]
        return safe_factorial(sum(ee))//prod(factorial(e) for e in ee)
    if op == "ordered_factors": return ordered_factorizations(n)
    if op == "reciprocal_divisor_numerator": return Fraction(sigma(n), n).numerator
    if op == "reciprocal_divisor_denominator": return Fraction(sigma(n), n).denominator
    if op == "reduced_residue_product":
        work(n)
        return product(k for k in range(1, n+1) if gcd(k, n) == 1)
    if op == "fullprime_divisor_sum": return sum(d for d in divisors(n) if d % rad(n) == 0)
    if op == "sigma_prime_shift": return sigma(prime_shift(n, 1))
    if op == "odd_predecessor_multiplicative":
        def odd(k):
            while k % 2 == 0: k //= 2
            return k
        return product(power(odd(p-1), e) for p, e in factors(n))
    if op == "prime_minus_one_product": return product(prime(j)-1 for j in range(1, n+1))
    if op == "chernoff": return product(power(prime(j), n-j+1) for j in range(1, n+1))
    if op == "adjacent_prime_sum": return prime(n)+prime(n+1)
    if op == "prime_digit_sum": return sum(digits(prime(n)))
    if op in ("derivative_ratio_num", "derivative_ratio_den"):
        r = sum((Fraction(e, p) for p, e in factors(n)), Fraction(0))
        return r.numerator if op.endswith("num") else r.denominator
    if op == "lpf_occurrences":
        if n < 2: return n
        p = factors(n)[0][0]
        work(n)
        return sum(factors(k)[0][0] == p for k in range(2, n+1))
    if op == "least_nondivisor":
        k = 1
        while n % k == 0: k += 1
        return k
    if op == "kempner":
        if n == 1: return 1
        ans = 0
        for p, e in factors(n):
            lo, hi = 0, p*e
            while lo+1 < hi:
                mid = (lo+hi)//2
                z, q = 0, mid
                while q: q //= p; z += q
                if z >= e: hi = mid
                else: lo = mid
            ans = max(ans, hi)
        return ans
    if op == "composite_count":
        work(n)
        return sum(not isprime(k) for k in range(4, n+1))
    if op == "semiprime_count":
        work(n)
        return sum(sum(e for p, e in factors(k)) == 2 for k in range(1, n+1))
    if op == "primepower_char": return int(n >= 1 and len(factors(n)) <= 1)
    if op == "primepower_count":
        work(n)
        return sum(len(factors(k)) <= 1 for k in range(1, n+1))
    if op == "next_prime_gap":
        p = n+1
        while not isprime(p): p += 1; work(p-n)
        return p-n
    if op == "square_floor": return isqrt(n)**2
    if op == "triangle_multiple":
        for k in range(1, 2*n+1):
            work(k)
            if (k*(k+1)//2) % n == 0: return k
    if op == "oblong_multiple":
        for k in range(1, n+1):
            work(k)
            if (k*(k+1)) % n == 0: return k
    if op == "phi_residue_sum":
        if n == 1: return 1
        phi = product((p-1)*p**(e-1) for p, e in factors(n))
        return n*phi//2
    if op == "roots_unity":
        return product(1 if p == 2 and e == 1 else 2 if p != 2 or e == 2 else 4 for p, e in factors(n))
    if op == "subtract_gpf_steps":
        k, r = n, 0
        while k & (k-1):
            k -= k//factors(k)[-1][0]
            r += 1
            work(r)
        return r
    if op == "prime_shift_min":
        if n == 1: return 1
        fs = [(prime_index(p), e) for p, e in factors(n)]
        shift = min(i for i, e in fs)-1
        return product(power(prime(i-shift), e) for i, e in fs)
    if op == "harmonic_num" or op == "harmonic_den":
        work(n)
        r = sum((Fraction(1, k) for k in range(1, n+1)), Fraction(0))
        return r.numerator if op.endswith("num") else r.denominator
    if op == "hyperfactorial": return product(power(k, k) for k in range(1, n+1))
    if op == "binomial_row_product": return product(binomial(n, k) for k in range(n+1))
    if op == "factorial_divisors":
        work(n)
        r, j = 1, 1
        while prime(j) <= n:
            p, z, q = prime(j), 0, n
            while q: q //= p; z += q
            r = multiply(r, z+1)
            j += 1
        return r
    if op == "left_factorial": return sum(safe_factorial(k) for k in range(n))
    if op == "triple_factorial": return product(range(n, 0, -3))
    if op == "concat_descending":
        work(n)
        ans = 0
        for k in range(n, 0, -1): ans = multiply(ans, power(10, decimal_length(k)))+k
        return ans
    if op == "pisano": return fib_mod_stat(n, True)
    if op == "fib_entry": return fib_mod_stat(n, False)
    if op == "binary_reciprocal_period":
        q = n
        while q % 2 == 0: q //= 2
        if q == 1: return 1
        k, r = 1, 2 % q
        while r != 1: k, r = k+1, 2*r % q; work(k)
        return k
    if op == "sqrt_cf_period": return pell_period(n)
    if op == "pascal_flat":
        r = (isqrt(8*n+1)-1)//2
        k = n-r*(r+1)//2
        return binomial(r, k)
    if op == "xor_antidiagonal":
        r = (isqrt(8*n+1)-1)//2
        k = n-r*(r+1)//2
        return k ^ (r-k)
    if op == "pascal_nondiv3": return prod(d+1 for d in digits(n, 3))
    if op == "goldbach_count":
        work(n)
        return sum(isprime(p) and isprime(n-p) for p in range(2, n//2+1))
    if op == "two_squares":
        work(isqrt(n))
        return sum(1 if n-x*x == 0 else 2 for x in range(-isqrt(n), isqrt(n)+1) if isqrt(n-x*x)**2 == n-x*x)
    if op == "three_squares":
        work(n)
        return sum(1 if n-x*x-y*y == 0 else 2
                   for x in range(-isqrt(n), isqrt(n)+1)
                   for y in range(-isqrt(n-x*x), isqrt(n-x*x)+1)
                   if isqrt(n-x*x-y*y)**2 == n-x*x-y*y)
    if op == "partition_sum": return sum(partition_prefix(n))
    if op == "partition_total_parts":
        pp = partition_prefix(n)
        return sum(pp[n-j]*tau(j) for j in range(1, n+1))
    if op == "mertens": return sum(mu(k) for k in range(1, n+1))
    if op == "recaman":
        work(n)
        a, used = 0, {0}
        for k in range(1, n+1):
            a = a-k if a-k >= 0 and a-k not in used else a+k
            used.add(a)
        return a
    if op == "hofstadter_conway":
        work(n)
        aa = [0, 1, 1]
        for k in range(3, n+1): aa.append(aa[aa[-1]]+aa[k-aa[-1]])
        return aa[n]
    if op == "ekg":
        work(n)
        if n == 1: return 1
        aa, used = [1, 2], {1, 2}
        for k in range(3, n+1):
            candidates = []
            for p, e in factors(aa[-1]):
                q = p
                while q in used: q += p
                candidates.append(q)
            z = min(candidates)
            aa.append(z); used.add(z)
        return aa[n-1]
    if op == "enumerate": return enumeration(model["predicate"], n-model["offset"]+1, model["start"])
    if op == "two_special_local":
        return product(2**(e+1)-1 if p == 2 else p**e-1 for p, e in factors(n))
    raise ValueError(f"unknown operation {op}")
