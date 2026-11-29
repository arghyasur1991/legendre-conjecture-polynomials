"""The exact chain for one small field, in exact fractions (lean/LegendrePoly/ThreeFactors/ExactChain.lean, SmallFields.lean).

Buchstab's sum is taken prime by prime, each prime of degree k against Selberg's sum over the primes of degree
below k and the primes of degree k before it:

    L  = 1 - sum_{k<=z} sum_{i<pi(k)} q^-k / Gb(k, i, (m-k)//2),
    Gb(k, i, xi) = sum_{t<=min(i, xi//k)} C(i,t) c_k^t G(k-1, xi - t k),   c_k = 1/(q^k - 1),   G(k, xi) = Gb(k, pi(k), xi)

and the value is L - K1 - N, with K1 and N as in Chain.lean. In mode "exact" the primes of degree between z and m
are counted exactly; in mode "semi" by pi(k) <= q^k/k, which is the form proved in Lean (`exact_chain_ge`).

    python3 tools/exact_chain_design.py semi 29      q = 2, 3, 4: the best z and the value for every m up to 29

A design study: it shows which z to use. Lean's kernel evaluates the same numbers itself (`cert_two`,
`cert_three`, `cert_four`).
"""
import sys
from fractions import Fraction as Fr
from math import comb
from functools import lru_cache

def prime_counts(q, top):
    pi = [0] * (top + 1)
    for k in range(1, top + 1):
        pi[k] = (q ** k - sum(d * pi[d] for d in range(1, k) if k % d == 0)) // k
    return pi

def run(q, m, z, kind):
    pi = prime_counts(q, m)
    @lru_cache(None)
    def Gb(k, i, xi):
        if k == 0: return Fr(1)
        c = Fr(1, q ** k - 1)
        return sum(comb(i, t) * c ** t * Gb(k - 1, pi[k - 1] if k > 1 else 0, xi - t * k) for t in range(0, min(i, xi // k) + 1))
    def G(k, xi): return Gb(k, pi[k], xi) if k > 0 else Fr(1)
    L = Fr(1)
    for k in range(1, z + 1):
        xi = (m - k) // 2
        for i in range(pi[k]):
            L -= Fr(1, q ** k) / Gb(k, i, xi)
    K1 = N = Fr(0)
    for k in range(z + 1, m):
        w = (1 - Fr(k, m)) / 2
        dens = Fr(pi[k], q ** k) if kind == "exact" else Fr(1, k)
        for i in range(1, m // k + 1):
            K1 += dens * Fr(1, q ** ((i - 1) * k)) * w / G(z, (m - i * k) // 2)
        N += dens * w * (2 * m // k - m // k) * Fr(1, q ** (m - k))
    return L - K1 - N

if __name__ == "__main__":
    kind = sys.argv[1]; top = int(sys.argv[2])
    for q in (2, 3, 4):
        row = []
        for m in range(2, top + 1):
            zmax = 5 if q == 2 else (3 if q == 3 else 2)
            b = max(((run(q, m, z, kind), z) for z in range(0, min(m, zmax + 1))), key=lambda t: t[0])
            row.append(f"{m}:{float(b[0]):.3f}(z{b[1]})")
        print(q, kind, " ".join(row), flush=True)
