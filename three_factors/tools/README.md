# Tools

What each program reproduces. Run them from this topic's folder, `three_factors/` (the paths `tools/`, `docs/` below are
its own; Lean files are in `../lean/LegendrePoly/ThreeFactors/`). Python 3.10 or later; no packages
beyond the standard library. None of these programs is trusted by the Lean proofs.

## For the Lean proof of the three-factor theorem

| Program | What it does | Output |
|---|---|---|
| `chain_certificates.py write` | Chooses the sieving limit `z` and Rankin's parameters `v_k` for every `m` from 2 to 359, checks each certificate in exact fractions with the same operations as the Lean definitions (`PhiLow ≥ 1/(7m)`), and writes the Lean files | `CertData.lean`, `Certs1.lean` … `Certs6.lean`, `Certs.lean`. About a second (the kernel's evaluation of the same numbers in `lake build` is what takes minutes) |
| `chain_certificates.py check Q lo hi` | The exact check alone, for `m` from `lo` to `hi` with `z = ⌊(m+2)/8⌋` | prints `PhiLow·z` |
| `exact_chain_design.py exact\|semi top` | The exact chain for `q = 2, 3, 4` in exact fractions, for every `m ≤ top`: the best `z` and the value. `semi` is the form proved in Lean (`ExactChain.lean`) | prints a table |
| `lean_chain_design.py uniform Q lo hi lean` | The expression of the chain (`Chain.lean`) in floating point, with the best `z`: where it is positive for every `q ≥ Q` | prints a table |
| `large_m_design.py` | The bounds for a general sieving limit (`LargeGam.lean`, `LargeR.lean`, `LargeK.lean`) in floating point, for `z` from a start value to 3000 and every `m` with `9z ≤ m ≤ 9z + 8` | prints the least margin |
| `large_m_constants.py` | The constants of the eight ranges in `LargeK.lean`, in exact fractions | prints them |

The last four are design studies: they show where the parameters and the case distinction of the Lean proof
come from. No statement rests on them.
