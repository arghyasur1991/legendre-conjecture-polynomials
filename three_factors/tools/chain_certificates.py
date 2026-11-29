"""Certificates for the chain (claim C-071): the parameters, an exact check, and the Lean files.

For each m the Lean theorem `chain_cert_ge` (lean/LegendrePoly/ThreeFactors/ChainEval.lean) needs a sieving limit z < m and, for
each k <= z, a rational v_k >= 1, such that the rational number PhiLow is at least 1/(7m) (which gives the
positivity and the count q^m/(7m)). This program

  * chooses z by a formula and v_k (numerators over 1024, one list for each z) by a search in floating point;
  * recomputes PhiLow in exact rational arithmetic, operation for operation as the Lean definitions do
    (rUp, sqUp, expUp, HsQ, epsMQ, DkUp, SkUp, ThQ, hdUp, gamLow, RUp, K1Up, NUp), so that a certificate is known
    to pass before Lean is asked;
  * writes the Lean files with the tables and the statements `decide +kernel` has to evaluate.

Nothing here is trusted: Lean's kernel evaluates the same numbers itself.

    python3 tools/chain_certificates.py check Q lo hi      exact check of every m in [lo, hi]
    python3 tools/chain_certificates.py write              writes lean/LegendrePoly/ThreeFactors/Cert*.lean
"""
import math
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from pathlib import Path

S_EXP = 22                 # exp x <= (1 - x/2^s)^(-2^s)
D_RND = 10 ** 15           # rounding to multiples of 1/D
DEN = 1024                 # v = n/1024
LEAN = Path(__file__).resolve().parents[2] / "lean" / "LegendrePoly" / "ThreeFactors"


def z_of(Q, m):
    return (m + 2) // 8


def ceil_fr(x):
    return -((-x.numerator) // x.denominator)


def r_up(x):
    return Fr(ceil_fr(x * D_RND), D_RND)


def exp_up(x):
    a = 1 / (1 - x / 2 ** S_EXP)
    for _ in range(S_EXP):
        a = r_up(a * a)
    return a


@lru_cache(None)
def hs_eps(Q, z):
    return (sum((Fr(1, i) for i in range(1, z + 1)), Fr(0)) +
            sum((Fr(2, d * Q ** (d * (z // d))) for d in range(1, z + 1)), Fr(0)))


@lru_cache(None)
def dk_term(Q, d):
    return r_up(Fr(1, d) * (1 + Fr(1, Q ** d - 1)))


@lru_cache(None)
def e_dk(Q, k, z):
    return exp_up(sum((dk_term(Q, d) for d in range(k, z + 1)), Fr(0)))


@lru_cache(None)
def e_sk(n, k):
    v = Fr(n, DEN)
    return exp_up(sum((r_up((v ** j - 1) / j) for j in range(1, k + 1)), Fr(0)))


@lru_cache(None)
def gam_low(z, top):
    out, hd, g = [Fr(1)], Fr(0), Fr(1)
    for j in range(1, top + 1):
        if z < j:
            hd += r_up(Fr(1, j))
        g += max(Fr(0), 1 - hd)
        out.append(g)
    return out


def phi_low(Q, m, z, ns):
    """PhiLow, or None when a side condition of CertOK fails.  ns[k-1] is the numerator of v_k."""
    if not z < m or len(ns) < z:
        return None
    a = hs_eps(Q, z)
    if not a < 2 ** S_EXP:
        return None
    R = Fr(0)
    for k in range(1, z + 1):
        n = ns[k - 1]
        if n < DEN:
            return None
        v = Fr(n, DEN)
        th = r_up(e_sk(n, k) / v ** ((m - k) // 2 + 1))
        if not th < 1:
            return None
        R += r_up(Fr(1, k) * e_dk(Q, k, z) * (th / (1 - th)))
    g = gam_low(z, m // 2 + 1)
    K1 = N = Fr(0)
    for k in range(z + 1, m):
        w = Fr(1, k) * (1 - Fr(k, m))
        for i in range(1, m // k + 1):
            K1 += r_up(w * (Fr(1, Q ** ((i - 1) * k)) / g[(m - i * k) // 2]))
        N += r_up(w * (2 * m // k - m // k) / Q ** (m - k))
    return (1 / exp_up(a)) * (1 - R) - K1 / 2 - N / 2


# ---------------------------------------------------------------------------------------------------------
# the parameters

def best_v(k, xi):
    """The numerator n of v = n/1024 that makes S(v) - (xi+1) log v small (floating point)."""
    def f(c):
        v = math.exp(c / k)
        return sum((v ** j - 1) / j for j in range(1, k + 1)) - (xi + 1) * c / k
    lo, hi = 0.001, 14.0
    for _ in range(80):
        a = lo + (hi - lo) / 3
        b = hi - (hi - lo) / 3
        if f(a) < f(b):
            hi = b
        else:
            lo = a
    return max(DEN + 1, round(math.exp((lo + hi) / 2 / k) * DEN))


@lru_cache(None)
def v_table(z, m_ref):
    return tuple(best_v(k, (m_ref - k) // 2) for k in range(1, z + 1))


def table_for(z):
    """One list of numerators for each z, tuned for a typical m of that z."""
    return v_table(z, 8 * z + 2)


def check(Q, lo, hi):
    worst = None
    for m in range(lo, hi + 1):
        z = z_of(Q, m)
        val = phi_low(Q, m, z, table_for(z))
        ok = val is not None and val > 0
        if worst is None or (val is not None and val * max(z, 1) < worst[0]):
            worst = (float(val) * max(z, 1) if val is not None else -1, m, z)
        if not ok:
            print(f"FAILS: Q={Q} m={m} z={z} PhiLow={None if val is None else float(val)}", flush=True)
        elif m % 25 == 0 or m <= 40:
            print(f"Q={Q} m={m} z={z}: PhiLow*z = {float(val)*max(z,1):.5f}", flush=True)
    print(f"least PhiLow*z: {worst}")


# ---------------------------------------------------------------------------------------------------------
# q >= 5, 2 <= m <= 29

def z_five(m):
    return 0 if m <= 8 else 1 if m <= 11 else 2 if m <= 20 else 3 if m <= 27 else 4


M_REF_FIVE = {1: 10, 2: 16, 3: 24, 4: 29}          # the m each list of parameters is tuned for


def table_five(z):
    return v_table(z, M_REF_FIVE[z]) if z else ()


def scan5():
    """q >= 5, 2 <= m <= 29: the best z for each m, with Rankin parameters tuned for that m."""
    for m in range(2, 30):
        best = None
        for z in range(0, min(m, 6)):
            ns = v_table(z, m)
            val = phi_low(5, m, z, ns)
            if val is not None and (best is None or val > best[0]):
                best = (val, z, ns)
        print(f"m={m}: z={best[1]} PhiLow={float(best[0]):.5f}", flush=True)


def check5():
    worst = None
    for m in range(2, 30):
        z = z_five(m)
        val = phi_low(5, m, z, table_five(z))
        assert val is not None and 7 * m * val >= 1, (m, z, val)
        if worst is None or val < worst[0]:
            worst = (val, m, z)
    print(f"q >= 5, m = 2..29: all positive; least PhiLow = {float(worst[0]):.5f} at m={worst[1]} z={worst[2]}")


# ---------------------------------------------------------------------------------------------------------
# the Lean files

M_TOP = 359          # the estimate for general z (LargeK.lean, `largeM_ge`) starts at m = 360
FILES = [(30, 189), (190, 242), (243, 280), (281, 310), (311, 336), (337, 359)]
CHUNK = 12           # values of m in one kernel evaluation (fewer for large m)


def lean_list(ns):
    return "[" + ", ".join(str(n) for n in ns) + "]"


def write():
    for m in range(30, M_TOP + 1):
        z = z_of(2, m)
        val = phi_low(2, m, z, table_for(z))
        assert val is not None and 7 * m * val >= 1, (m, z, val)
    check5()
    zmax = z_of(2, M_TOP)
    head = ("import LegendrePoly.ThreeFactors.ChainEval\n\n/-!\n# Certificates for the chain: the parameters\n\n"
            "Generated by `three_factors/tools/chain_certificates.py write`; do not edit by hand.\n\n"
            "`vTab`: Rankin's parameters as numerators over 1024, one list for each sieving limit `z` (entry `z - 1`,\n"
            "the `k`-th number for the degree `k`). `zOf m = (m + 2) / 8` is the sieving limit used for `m`.\n"
            "The tables carry no authority: `CertOK` is evaluated by the kernel for every `m`.\n-/\n\n"
            "namespace LegendrePoly\n\n")
    body = "/-- Rankin's parameters for every `q`, `30 ≤ m ≤ %d`. -/\ndef vTab : List (List ℕ) := [\n  " % M_TOP
    body += ",\n  ".join(lean_list(table_for(z)) for z in range(1, zmax + 1)) + "]\n\n"
    body += ("/-- Rankin's parameter for the sieving limit `z` and the degree `k`. -/\n"
             "def vOf (z k : ℕ) : ℚ := (((vTab.getD (z - 1) []).getD (k - 1) 1024 : ℕ) : ℚ) / 1024\n\n"
             "/-- The sieving limit used for `m`. -/\ndef zOf (m : ℕ) : ℕ := (m + 2) / 8\n\n")
    body += "/-- Rankin's parameters for `q ≥ 5`, `2 ≤ m ≤ 29`. -/\ndef vTabFive : List (List ℕ) := [\n  "
    body += ",\n  ".join(lean_list(table_five(z)) for z in range(1, 5)) + "]\n\n"
    body += ("def vFive (z k : ℕ) : ℚ := (((vTabFive.getD (z - 1) []).getD (k - 1) 1024 : ℕ) : ℚ) / 1024\n\n"
             "/-- The sieving limit used for `m` when `q ≥ 5` and `m ≤ 29`. -/\n"
             "def zFive (m : ℕ) : ℕ := if m ≤ 8 then 0 else if m ≤ 11 then 1 else if m ≤ 20 then 2 else "
             "if m ≤ 27 then 3 else 4\n\n")
    body += ("set_option maxRecDepth 1000000 in\n/-- `q ≥ 5`, `2 ≤ m ≤ 29`. -/\n"
             f"theorem cert_five : ∀ m ∈ Finset.Icc 2 29, CertOK {S_EXP} (10 ^ 15) 5 m (zFive m) (vFive (zFive m)) := by\n"
             "  decide +kernel\n\nend LegendrePoly\n")
    (LEAN / "CertData.lean").write_text(head + body)
    names = []
    for idx, (lo, hi) in enumerate(FILES):
        nm = f"Certs{idx + 1}"
        src = ("import LegendrePoly.ThreeFactors.CertData\n\n/-!\n# Certificates for the chain, `%d ≤ m ≤ %d`, every `q`\n\n"
               "Generated by `three_factors/tools/chain_certificates.py write`; do not edit by hand.\n"
               "Each statement is evaluated by Lean's kernel (`decide +kernel`).\n-/\n\nnamespace LegendrePoly\n\n") % (lo, hi)
        chunks = []
        a = lo
        while a <= hi:
            step = CHUNK if a < 120 else 8 if a < 250 else 5
            b = min(hi, a + step - 1)
            chunks.append((a, b))
            a = b + 1
        for a, b in chunks:
            src += ("set_option maxRecDepth 1000000 in\n"
                    f"theorem cert_{a}_{b} : ∀ m ∈ Finset.Icc {a} {b}, CertOK {S_EXP} (10 ^ 15) 2 m (zOf m) (vOf (zOf m)) := by\n"
                    "  decide +kernel\n\n")
        src += (f"/-- Every `m` from {lo} to {hi}. -/\n"
                f"theorem certs_{lo}_{hi} : ∀ m, {lo} ≤ m → m ≤ {hi} → CertOK {S_EXP} (10 ^ 15) 2 m (zOf m) (vOf (zOf m)) := by\n"
                "  intro m h1 h2\n")
        for j, (a, b) in enumerate(chunks):
            if j < len(chunks) - 1:
                src += f"  by_cases h_{b} : m ≤ {b}\n  · exact cert_{a}_{b} m (Finset.mem_Icc.2 ⟨by omega, h_{b}⟩)\n"
            else:
                src += f"  exact cert_{a}_{b} m (Finset.mem_Icc.2 ⟨by omega, h2⟩)\n"
        src += "\nend LegendrePoly\n"
        (LEAN / f"{nm}.lean").write_text(src)
        names.append((nm, lo, hi))
    src = ("".join(f"import LegendrePoly.ThreeFactors.{nm}\n" for nm, _, _ in names) +
           "\n/-!\n# Certificates for the chain: every `m` from 30 to %d, every `q`\n\n"
           "Generated by `three_factors/tools/chain_certificates.py write`; do not edit by hand.\n-/\n\n"
           "namespace LegendrePoly\n\n" % M_TOP)
    src += (f"theorem certs_all : ∀ m, 30 ≤ m → m ≤ {M_TOP} → CertOK {S_EXP} (10 ^ 15) 2 m (zOf m) (vOf (zOf m)) := by\n"
            "  intro m h1 h2\n")
    for j, (nm, lo, hi) in enumerate(names):
        if j < len(names) - 1:
            src += f"  by_cases h_{hi} : m ≤ {hi}\n  · exact certs_{lo}_{hi} m (by omega) h_{hi}\n"
        else:
            src += f"  exact certs_{lo}_{hi} m (by omega) h2\n"
    src += "\nend LegendrePoly\n"
    (LEAN / "Certs.lean").write_text(src)
    print("written:", "CertData.lean", ", ".join(nm + ".lean" for nm, _, _ in names), "Certs.lean")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "check":
        check(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif mode == "scan5":
        scan5()
    elif mode == "check5":
        check5()
    elif mode == "write":
        write()
