"""The expression of the chain (lean/LegendrePoly/ThreeFactors/Chain.lean, `chain_pos`) in floating point.

For 2 <= Q <= q, a sieving limit z < m and the best Rankin parameters:

    Phi(Q, m, z) = exp(-(H_z + eps)) (1 - R) - K1 - N
    R   = sum_{k<=z} (1/k) exp(D_k) theta_k/(1-theta_k),   D_k = sum_{d=k..z} (1/d)(1 + 1/(Q^d - 1))
    theta_k = min_v exp(sum_{j<=k} (v^j-1)/j) / v^(xi_k+1),  xi_k = (m-k)//2
    K1  = (1/2) sum_{z<k<m} (1/k)(1-k/m) sum_{i<=m//k} Q^-((i-1)k) / gam1(z, (m-ik)//2)
    N   = (1/2) sum_{z<k<m} (1/k)(1-k/m) (2m//k - m//k) Q^(k-m)
    eps = sum_{d<=z} 2/(d Q^(d (z//d)))              ("lean": the form proved in Mertens.lean)

If Phi > 0 for one z, every block of degree 2m over every F_q with q >= Q holds a polynomial with at most three
irreducible factors. This script shows where that is the case; it is a design study and proves nothing. The
statements themselves are certified in exact arithmetic by tools/chain_certificates.py and by Lean.

    python3 tools/lean_chain_design.py uniform Q lo hi lean      the best z and Phi*m for lo <= m <= hi
"""
import math, sys
from fractions import Fraction as Fr

def H(n): return sum(1.0 / i for i in range(1, n + 1))

def eps(z, Q, kind):
    t = 0.0
    for d in range(1, z + 1):
        I = z // d
        if kind == "lean": t += 2.0 / (d * float(Q) ** (d * I))
        else: t += (1.0 / d) * float(Q) ** (-d * I) / ((I + 1) * (1 - float(Q) ** -d))
    return t

def theta(k, xi):
    best = 1e9
    for c10 in range(1, 600):
        c = c10 / 40.0
        v = math.exp(c / k)
        s = sum((v ** j - 1) / j for j in range(1, k + 1))
        best = min(best, s - (xi + 1) * math.log(v))
    return math.exp(best)

def gam1(z, xi):
    acc = 0.0
    for j in range(0, xi + 1):
        acc += max(0.0, 1 - sum(1.0 / i for i in range(z + 1, j + 1)))
    return acc

def chain(m, z, Q, kind="lean"):
    Hz = H(z)
    V = math.exp(-Hz - eps(z, Q, kind))
    R = 0.0
    for k in range(1, z + 1):
        th = theta(k, (m - k) // 2)
        if th >= 1: return None
        D = sum((1.0 / d) * (1 + 1.0 / (float(Q) ** d - 1)) for d in range(k, z + 1))
        R += (1.0 / k) * math.exp(D) * th / (1 - th)
    L = V * (1 - R)
    g = [gam1(z, x) for x in range(0, m // 2 + 1)]
    K1 = N = 0.0
    for k in range(z + 1, m):
        w = (1 - k / m) / 2
        for i in range(1, m // k + 1):
            K1 += (1.0 / k) * float(Q) ** (-(i - 1) * k) * w / g[(m - i * k) // 2]
        N += (1.0 / k) * w * (2 * m // k - m // k) * float(Q) ** (k - m)
    return L - K1 - N, L, K1, N, R

def best(m, Q, kind):
    b = None
    zs = range(0, max(1, min(m, m // 3 + 1))) if m <= 60 else sorted({max(1, round(m / s)) for s in (5, 6, 7, 8, 9, 10, 11, 12)})
    for z in zs:
        if z >= m: continue
        r = chain(m, z, Q, kind)
        if r and (b is None or r[0] > b[0]): b = r + (z,)
    return b

if __name__ == "__main__":
    mode = sys.argv[1]
    assert mode == "uniform", "usage: lean_chain_design.py uniform Q lo hi lean"
    Q = int(sys.argv[2]); lo = int(sys.argv[3]); hi = int(sys.argv[4]); kind = sys.argv[5] if len(sys.argv) > 5 else "lean"
    bad = []
    for m in range(lo, hi + 1):
        b = best(m, Q, kind)
        if b is None or b[0] <= 0: bad.append(m)
        if b: print(f"Q={Q} m={m}: z={b[5]} Phi*m={b[0]*m:.4f} L*m={b[1]*m:.3f} K1*m={b[2]*m:.3f} N*m={b[3]*m:.3f} R={b[4]:.4f}", flush=True)
    print("not positive:", bad)
