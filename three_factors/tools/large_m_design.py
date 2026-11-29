"""The estimate for a general sieving limit (lean/LegendrePoly/ThreeFactors/LargeGam.lean, LargeR.lean, LargeK.lean), in
floating point: for z >= z0 and m = 9z + r, 0 <= r <= 8, an upper bound of K1 and of R and a lower bound of the main
term, in the form the Lean proof takes but with exact logarithms in place of its rational bounds.

    python3 tools/large_m_design.py      the least margin (times z) over z0 <= z < 3000, for several z0

A design study: it shows that the estimate has room from z = 40 on. It proves nothing.
"""
import math, sys

def H(n): return sum(1.0 / i for i in range(1, n + 1))

RHO = [1.0, 1.25, 1.5, 1.75, 2.0, 2.25, 2.5]
def c(rho): return 2 * rho - 1 - rho * math.log(rho)

def bounds(z, r, z0, verbose=False):
    m = 9 * z + r
    cV = math.exp(-H(z0)) * z0
    eps = z * 2.0 ** (-min(z // 2, 1000))
    # R
    th = lambda A: math.e ** 3 / 4.0 ** A
    tau = lambda A: th(A) / (1 - th(A))
    a11, a13, a2 = (9 * z) // 11, (9 * z) // 13, z // 2
    efac = math.exp(4 * 2.0 ** (-min(a2, 1000)))
    RA = tau(4) * z * (1 / a11 - 1 / z) * efac
    RB = tau(5) * z * (1 / a13 - 1 / a11) * efac
    RC = tau(6) * z * (1 / a2 - 1 / a13) * efac
    cTh = math.e ** 3 * 81 / (65536 * 16)
    RD = 12.2 * 1.002 * cTh / 2
    R = RA + RB + RC + RD
    L = (cV / z) * (1 - eps) * (1 - R)
    # K1, i = 1: region I (k > m - 2z)
    T = (2.0 / m) * (2 * z - 1) / (m - 2 * z + 1)
    # blocks: t_l = ceil(rho_l z); block l: k in (m - 2 t_{l+1}, m - 2 t_l], top block k in (z, m - 2 t_7]
    t = [-(-int(4 * rho) * z // 4) for rho in RHO]          # ceil(rho z), rho a multiple of 1/4
    for l in range(7):
        B = m - 2 * t[l]
        A = (m - 2 * t[l + 1]) if l < 6 else z
        if B <= A: continue
        T += (math.log(B / A) - (B - A) / m) / (c(RHO[l]) * z)
    # i >= 2 and N: crude
    small = (m * m * 1.5) * 2.0 ** (-min(z, 1000))
    K1 = T / 2 + small
    if verbose:
        print(f"z={z} r={r}: L*z={L*z:.4f} R={R:.4f} K1*z={K1*z:.4f} margin*z={(L-K1)*z:.4f}")
    return (L - K1) * z, L * z, K1 * z, R

if __name__ == "__main__":
    for z0 in (30, 40, 50, 60, 80, 100):
        worst = min((bounds(z, r, z0)[0], z, r) for z in range(z0, 3000) for r in range(9))
        print(f"z0={z0}: least margin*z = {worst[0]:.4f} at z={worst[1]} r={worst[2]}", flush=True)
    for z in (40, 60, 100, 1000, 100000):
        bounds(z, 0, 40, True); bounds(z, 8, 40, True)
