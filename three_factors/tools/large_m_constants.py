"""The constants of the eight ranges in lean/LegendrePoly/ThreeFactors/LargeK.lean (`Tsum_le`), in exact fractions.

For each of the six middle ranges, with rho' its upper ratio and c the lower bound of gam1(z, xi)/z in it, the
bound for the range times z is at most lam whenever

    (z + 3)(rho' z + 3/4) <= lam c 9 z ((9 - 2 rho') z - 3/2)        for every z >= 40.

The script prints the least lam (rounded up to five places), the coefficients of the quadratic that Lean proves
non-negative, and the totals that enter `large_expr_ge`.

    python3 tools/large_m_constants.py
"""
from fractions import Fraction as Fr
blocks = [  # (rho', c)
    (Fr(5, 4), Fr(1)),
    (Fr(3, 2), 2 * Fr(5, 4) - 1 - Fr(5, 4) * Fr(2235, 10000)),
    (Fr(7, 4), 2 * Fr(3, 2) - 1 - Fr(3, 2) * Fr(406, 1000)),
    (Fr(2), 2 * Fr(7, 4) - 1 - Fr(7, 4) * Fr(5605, 10000)),
    (Fr(9, 4), 2 * Fr(2) - 1 - 2 * Fr(6932, 10000)),
    (Fr(5, 2), 2 * Fr(9, 4) - 1 - Fr(9, 4) * Fr(812, 1000)),
]
tot = Fr(0)
for rp, c in blocks:
    f = lambda z: (z + 3) * (rp * z + Fr(3, 4)) / (c * 9 * z * ((9 - 2 * rp) * z - Fr(3, 2)))
    v40 = f(Fr(40))
    assert all(f(Fr(z)) <= v40 for z in range(40, 4000))
    lam = Fr(int(v40 * 100000) + 1, 100000)
    tot += lam
    # quadratic a z^2 - b z - d >= 0 : coefficients
    a = lam * c * 9 * (9 - 2 * rp) - rp
    b = lam * c * 9 * Fr(3, 2) + 3 * rp + Fr(3, 4)
    d = Fr(9, 4)
    print(f"rho'={rp} c={c} ({float(c):.6f}) value(40)={float(v40):.6f} lam={lam}  quad: a={float(a):.5f} b={float(b):.4f} d={float(d)}  at40={float(a*1600-b*40-d):.3f}")
c6 = 2 * Fr(5, 2) - 1 - Fr(5, 2) * Fr(9167, 10000)
top = (2 * Fr(6932, 10000) + Fr(1, 20) - Fr(79, 240)) / c6
print("c6", c6, float(c6), "top", float(top))
print("blocks sum", float(tot), "last", float(Fr(4, 63)), "T total", float(top + tot + Fr(4, 63)))
T = Fr(9030, 10000)
print("check T<=0.9030:", top + tot + Fr(4, 63) <= T)
L = Fr(5544, 10000) * (1 - Fr(524, 10000))
print("L", float(L), "K1", float(T / 2), "N", float(Fr(8, 81 * 40)), "margin", float(L - T / 2 - Fr(8, 81 * 40) - Fr(1, 1000)))
