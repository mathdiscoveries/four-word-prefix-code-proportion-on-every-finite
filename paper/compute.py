"""Numerical examples, finite cross-checks and Tables 1 and 3.

The figure scripts and Lean checks supply the plots and verification counts.
This program uses the standard library and exact integer and rational
arithmetic without reading the manuscript. It compares finite examples with
results proved here and formulas cited from Woryna, and tests inequalities
on finite ranges. None of these checks replaces a proof.

Conventions follow Woryna (arXiv:1804.02531): a code with length profile
L = (l_1, ..., l_m) is an ORDERED tuple of words with |w_i| = l_i; a tuple with
two equal words is neither uniquely decodable nor prefix-free.
"""

# Standard Library
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, factorial, gcd

# First Party
try:
    from ouropen_emit import Emitter
except ImportError:  # standalone run, e.g. python3 -I compute.py

    class Emitter:
        """Minimal stand-in that prints the checks when run outside the build."""

        def __init__(self) -> None:
            self.vals = {}
            self.tabs = {}
            self.results = []

        def emit(self, key, value, *args, **kwargs):
            self.vals[key] = value
            return value

        def emit_ratio(self, key, value, *args, **kwargs):
            self.vals[key] = value
            return value

        def emit_table(self, key, latex_rows):
            self.tabs[key] = latex_rows
            return latex_rows

        def check(self, name, condition, detail=''):
            self.results.append((name, bool(condition), detail))

        def save(self):
            passed = sum(ok for _, ok, _ in self.results)
            print(f'{passed}/{len(self.results)} exact checks passed; '
                  f'{len(self.vals)} values, {len(self.tabs)} tables.')
            for name, ok, detail in self.results:
                if not ok:
                    print(f'FAIL {name}: {detail}')
            if passed != len(self.results):
                raise SystemExit(1)

LETTERS = '0123456789'


def words(q, n):
    """For 2 <= q <= 10 and n >= 0, list length-n words on the first q digits."""
    return [''.join(w) for w in product(LETTERS[:q], repeat=n)]


def is_prefix_free(code):
    """No word is a prefix of a word at another index (equal words count)."""
    return not any(i != j and v.startswith(u)
                   for i, u in enumerate(code) for j, v in enumerate(code))


def is_ud(code):
    """Sardinas-Patterson test for an ordered tuple of nonempty words."""
    if len(set(code)) < len(code):
        return False
    base = set(code)
    tails = {v[len(u):] for u in base for v in base
             if u != v and v.startswith(u)}
    seen = set()
    while tails:
        if tails & base:
            return False
        seen |= tails
        new = set()
        for s in tails:
            for c in base:
                if c != s and c.startswith(s):
                    new.add(c[len(s):])
                elif s != c and s.startswith(c):
                    new.add(s[len(c):])
        tails = new - seen
    return True


def kraft(q, profile):
    return sum(Fraction(1, q**a) for a in profile)


def counts(q, profile):
    """Count (|UD_q(L)|, |PR_q(L)|) over ordered tuples for 2 <= q <= 10.

    The profile L consists of positive lengths.
    """
    ud = pr = 0
    for code in product(*(words(q, a) for a in profile)):
        if is_prefix_free(code):
            ud += 1
            pr += 1
        elif is_ud(code):
            ud += 1
    return ud, pr


def infimum(q):
    """The value T(q) of Theorems 1 and 2."""
    return Fraction(1, 24) if q == 2 else (1 - Fraction(2, q))**2


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def f_11c(q, c):
    """(1 - K) rho for the 3-profile (1,1,c), from the exact count."""
    t = Fraction(1, q)
    return (1 - 2 * t - t**c) * (1 - 2 * t) / (1 - (2 * t)**c)


def ud_2_12c(c):
    """Woryna 2020, Section 3: |UD_2(1,2,c)|."""
    return 3 * 2**(c + 1) - 2 * fib(c + 4) - 2 * (c % 2)


def f_2_12c(c):
    """(1 - K) rho for the binary 3-profile (1,2,c), c >= 3."""
    return Fraction(2**(c - 2) - 1, ud_2_12c(c))


def poly_mul(p, r):
    out = [Fraction(0)] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            out[i + j] += a * b
    return out


def poly_sub(p, r):
    n = max(len(p), len(r))
    p, r = p + [0] * (n - len(p)), r + [0] * (n - len(r))
    out = [Fraction(a - b) for a, b in zip(p, r)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def sorted_profiles(m, q, max_total):
    """Sorted m-profiles with Kraft sum <= 1 and total length <= max_total."""
    out = []
    for prof in combinations_with_replacement(range(1, max_total + 1), m):
        if sum(prof) <= max_total and kraft(q, prof) <= 1:
            out.append(prof)
    return out


def witness_box(e):
    """The binary 3-profile (1,2,3): the base case of the binary analysis."""
    codes = list(product(words(2, 1), words(2, 2), words(2, 3)))
    ud = sum(is_ud(c) for c in codes)
    pr = sum(is_prefix_free(c) for c in codes)
    slack = 1 - kraft(2, (1, 2, 3))
    assert (ud, pr) == (20, 8)
    f = slack * Fraction(pr, ud)
    assert f == Fraction(1, 20) > Fraction(1, 24)
    e.check('witness_123', True, 'UD_2(1,2,3) = 20, PR = 8, f = 1/20')


def two_profile_counts(e):
    """|PR_q(a,b)| = q^(a+b) - q^max, |UD_q(a,b)| = q^(a+b) - q^gcd."""
    cases = 0
    for q, top in ((2, 5), (3, 4)):
        for a in range(1, top + 1):
            for b in range(1, top + 1):
                ud, pr = counts(q, (a, b))
                e.check(f'two_{q}_{a}_{b}',
                        (ud, pr) == (q**(a + b) - q**gcd(a, b),
                                     q**(a + b) - q**max(a, b)),
                        f'q={q} ({a},{b}): ud={ud} pr={pr}')
                cases += 1
    e.emit('two_profile_cases', cases,
           note='brute-force (a,b) checks: q=2 a,b<=5; q=3 a,b<=4')


def one_letter_counts(e):
    """Both counts of Lemma 13, for j letters and one word of length c."""
    cases = 0
    grid = [(j, q, c) for j, q, top in ((2, 3, 5), (2, 4, 4), (2, 5, 3),
                                        (3, 4, 3), (3, 5, 2))
            for c in range(1, top + 1)]
    for j, q, c in grid:
        got = counts(q, (1,) * j + (c,))
        letters = factorial(q) // factorial(q - j)
        want = (letters * (q**c - j**c), letters * (q - j) * q**(c - 1))
        e.check(f'onel_{j}_{q}_{c}', got == want, f'{got} vs {want}')
        cases += 1
    e.emit('one_letter_cases', cases,
           note='brute-force checks of both one-letter counts (Lemma 13)')
    ud4 = [counts(4, (1, 1, 1, d))[0] for d in (1, 2, 3)]
    e.check('ud4_111d', ud4 == [24 * (4**d - 3**d) for d in (1, 2, 3)],
            str(ud4))
    rho4 = [Fraction(6 * 4**d, u) for d, u in zip((1, 2, 3), ud4)]
    e.check('rho4_closed', rho4 == [1 / (4 * (1 - Fraction(3, 4)**d))
                                    for d in (1, 2, 3)], str(rho4))
    e.emit('ud4_d2', ud4[1], note='|UD_4(1,1,1,2)| by brute force')
    e.emit('ud4_d3', ud4[2], note='|UD_4(1,1,1,3)| by brute force')
    e.emit('rho4_d2', rho4[1], note='rho_4(1,1,1,2)')
    e.emit('rho4_d3', rho4[2], note='rho_4(1,1,1,3)')


def binary_12c(e):
    """|UD_2(1,2,c)|: brute force, Woryna's formula and the bound 6(2^c-F)."""
    top = 9
    for c in range(1, top + 1):
        ud, pr = counts(2, (1, 2, c))
        e.check(f'b12_formula_{c}', ud == ud_2_12c(c), f'c={c} ud={ud}')
        e.check(f'b12_bound_{c}', ud <= 6 * (2**c - fib(c + 1)), f'c={c}')
        if c >= 2:
            e.check(f'b12_pr_{c}', pr == 2**c, f'c={c} pr={pr}')
    e.emit('binary_top', top, note='largest c in the brute-force (1,2,c) check')
    for c in range(3, 201):
        e.check(f'b12_gap_{c}', f_2_12c(c) > Fraction(1, 24), f'c={c}')
    for c in range(4, 201):
        lower = Fraction(2**(c - 2) - 1, 6 * (2**c - fib(c + 1)))
        e.check(f'b12_self_{c}', lower > Fraction(1, 24), f'c={c}')
    gaps = [f_2_12c(c) - Fraction(1, 24) for c in range(5, 201)]
    e.check('b12_gap_decreasing', all(x > y for x, y in zip(gaps, gaps[1:])),
            'f_2(1,2,c) - 1/24 decreases from c = 5')
    e.check('b12_gap_small', gaps[-1] < Fraction(1, 10**15), str(gaps[-1]))
    e.emit('binary_limit_top', 200,
           note='input_param: range c <= 200 of the exact (1,2,c) check')


SWEEP = {2: (14, 15), 3: (9, 9), 4: (7, 8), 5: (6, 6), 6: (5, 5)}


def sweep3(q, max_total):
    """Exact (1 - K) rho over sorted 3-profiles with K < 1."""
    out = []
    for prof in sorted_profiles(3, q, max_total):
        k = kraft(q, prof)
        if k < 1:
            ud, pr = counts(q, prof)
            out.append(((1 - k) * Fraction(pr, ud), prof))
    return out


def sweep4(q, max_total):
    """Exact rho over admissible sorted 4-profiles."""
    out = []
    for prof in sorted_profiles(4, q, max_total):
        ud, pr = counts(q, prof)
        out.append((Fraction(pr, ud), prof))
    return out


def sweeps(e):
    """Brute-force sweeps: f >= T(q) on 3-profiles, rho > T(q) on 4-profiles."""
    rows, ties, n3, n4 = [], [], 0, 0
    for q, (top3, top4) in SWEEP.items():
        three, four = sweep3(q, top3), sweep4(q, top4)
        e.check(f's3_{q}', all(f >= infimum(q) for f, _ in three), str(q))
        e.check(f's4_{q}', all(r > infimum(q) for r, _ in four), str(q))
        ties += [(q, p) for f, p in three if f == infimum(q)]
        f3, p3 = min(three)
        r4, p4 = min(four)
        n3, n4 = n3 + len(three), n4 + len(four)
        rows.append(' & '.join([
            str(q), tex_frac(infimum(q)), str(top3), str(len(three)),
            tex_frac(f3), str(p3), str(top4), str(len(four)), tex_frac(r4),
            str(p4)]) + r' \\')
    e.check('s3_single_tie', ties == [(4, (1, 1, 1))], str(ties))
    e.emit('sweep3_profiles', n3,
           note='3-profiles with K < 1 checked by brute force')
    e.emit('sweep4_profiles', n4,
           note='admissible 4-profiles checked by brute force')
    e.emit_table('sweep_table', '\n'.join(rows))


def closed_forms(e):
    """The (1,1,c) criterion 2^c (q-2) > q and the case identities in t."""
    for q in range(3, 41):
        for c in range(1, 61):
            if q == 3 and c == 1:
                continue
            gap = f_11c(q, c) - infimum(q)
            e.check(f'c11_{q}_{c}',
                    (gap > 0) == (2**c * (q - 2) > q) and gap >= 0,
                    f'q={q} c={c}')
    e.check('c11_tie', f_11c(4, 1) == Fraction(1, 4), 'f_4(1,1,1)')
    e.emit('closed_q_top', 40,
           note='input_param: largest b in the (1,1,c) sign check')
    e.emit('closed_c_top', 60,
           note='input_param: largest c in the (1,1,c) sign check')
    one, t = [Fraction(1)], [Fraction(0), Fraction(1)]
    one_minus_t = poly_sub(one, t)
    t2 = poly_mul(t, t)
    t3 = poly_mul(t2, t)
    one_minus_2t = poly_sub(one, [0, 2])
    lhs = poly_sub(poly_mul(poly_sub(one, t2), poly_sub(one_minus_t, t2)),
                   one_minus_2t)
    square = poly_mul(one_minus_t, one_minus_t)
    rhs = poly_mul(t, poly_sub(square, poly_sub([0], t3)))
    e.check('id_1bc', lhs == rhs, f'{lhs} {rhs}')
    cube = poly_mul(poly_mul(one_minus_t, one_minus_t), one_minus_t)
    sq = poly_mul(one_minus_2t, one_minus_2t)
    e.check('id_abc', poly_sub(cube, sq)
            == poly_mul(t, poly_sub(one_minus_t, t2)), 'cube - square')
    h = [(Fraction(1, 2) - Fraction(2, 2**b)) * (Fraction(1, 2)
          - Fraction(1, 2**b)) * Fraction(1, 2) / (1 - Fraction(1, 2**b))
         for b in range(3, 41)]
    e.check('h_increasing', all(x < y for x, y in zip(h, h[1:])), 'h(b)')
    e.check('h3', h[0] == Fraction(3, 56), str(h[0]))
    e.check('abc_binary', Fraction(1, 4) * Fraction(1, 2)
            * Fraction(3, 4) == Fraction(3, 32), '3/32')
    e.check('fib7', fib(7) == 13, 'F_7')


def tex_frac(x):
    x = Fraction(x)
    if x.denominator == 1:
        return f'${x.numerator}$'
    return f'${x.numerator}/{x.denominator}$'


def woryna_bounds(e):
    """Woryna 2018 bounds at m = 4 beside the exact value of Theorems 1-2."""
    m = 4
    rows = []
    for n in range(2, 7):
        rem = m % (n - 1)
        varsigma = Fraction(n - rem, n**(m // (n - 1) + 1))
        qnm = 1 if n >= m else Fraction(factorial(m - 1), (m - 1)**(m - 1))
        lower = qnm * varsigma**(m - 1)
        eta = 1 + sum(comb(m - 1, i) * Fraction(1, n**i - 1)
                      for i in range(1, m))
        ceil_log = next(k for k in range(1, m + 1) if n**k >= m)
        thm4 = 1 - Fraction(m - 1, n**ceil_log)
        exact = infimum(n)
        e.check(f'wb_{n}', lower < exact <= min(1 / eta, thm4), f'n={n}')
        cells = [str(n)] + [tex_frac(x) for x in (lower, exact, 1 / eta,
                                                   thm4)]
        rows.append(' & '.join(cells) + r' \\')
    e.emit_table('woryna_m4', '\n'.join(rows))


def main() -> None:
    e = Emitter()
    witness_box(e)
    two_profile_counts(e)
    one_letter_counts(e)
    binary_12c(e)
    sweeps(e)
    closed_forms(e)
    woryna_bounds(e)
    e.save()


if __name__ == '__main__':
    main()
