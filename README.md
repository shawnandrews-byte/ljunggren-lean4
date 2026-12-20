# A mod-p^4 refinement of Ljunggren's congruence, formalized in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25436495.svg)](https://doi.org/10.5281/zenodo.25436495)

Machine-checked, against Mathlib, with no `sorry` and no axioms beyond
`propext`, `Classical.choice`, `Quot.sound`: for every prime `p >= 5` and all
integers `a >= b >= 0`,

```
C(ap, bp) = C(a, b) * (1 - tau_p * a*b*(a-b) * p^3)   (mod p^4)
```

where `tau_p` is the quadratic coefficient of `F(x) = prod_{k=1}^{p-1} (x + k)`
divided by `p`. The dependence on `(a, b)` is exactly `a*b*(a-b)`: a single
integer per prime controls every pair.

The statement and the proof are **Bernoulli-free**. The classical route to a
mod-`p^4` refinement runs through Kummer's congruence, which Mathlib does not
have; defining `tau_p` by a coefficient instead of by `B_{p-3}` avoids
Bernoulli theory altogether, and no part of Mathlib's Bernoulli development is
used.

## What is and is not claimed

- **New here:** the mod-`p^4` refinement. We are not aware of a previous
  formalization of any `p^4` refinement of Ljunggren's congruence, bounded by
  the prior-art search recorded in `novelty_check.md`.
- **Not new:** the mod-`p^3` congruence itself, which was formalized
  independently about a month before this work (see `novelty_check.md`). We
  claim no priority for it and include our chain for it only as the substrate.
- **Not proved:** the Bernoulli form `3*tau_p = B_{p-3} (mod p)`. It is reduced
  to exactly one classical input, Glaisher's congruence, which a future Mathlib
  Kummer congruence would discharge; see `ljunggren_p4_bernoulli`.
- **Not formalized:** the identification of `tau_p` with
  `e_{p-3}(1,...,p-1)/p`. The development contains no elementary symmetric
  function. What *is* machine-checked is that the witness is unique modulo `p`
  (`ljunggren_p4_witness_unique`), which is all the statement can express,
  since the witness enters only as `t * p^3` modulo `p^4`.

## Main declarations

| theorem | file | statement |
|---|---|---|
| `ljunggren_p4_clean` | `LjunggrenBern.lean` | the refinement above, witness existentially bound |
| `ljunggren_p4_tau_unique` | `LjunggrenBern.lean` | existence together with uniqueness of the witness mod `p` |
| `ljunggren_p4_witness_unique` | `LjunggrenBern.lean` | any two admissible witnesses agree mod `p` |
| `ljunggren_p4_bernoulli` | `LjunggrenBern.lean` | Bernoulli form, conditional on Glaisher's congruence |
| `ljunggren_p4` | `LjunggrenBern.lean` | pre-division form of the refinement |
| `ljunggren` | `Ljunggren.lean` | the mod-`p^3` congruence (not new; see above) |
| `wolstenholme_harmonic` | `Ljunggren.lean` | `p^2` divides the numerator of `H_{p-1}` |

`LjunggrenBern.lean` is the complete development (60 theorems).
`README-ljunggren-p3.md` documents the mod-`p^3` file in detail.

## Proof architecture

Write `F(x) = prod_{k=1}^{p-1} (x + k) = P + Ax + Bx^2 + Ux^3 + ...` with
`P = (p-1)!`. Harmonic Wolstenholme supplies `p^2 | A`; the reflection symmetry
`F(-p-x) = F(x)`, which holds because `p-1` is even, forces `p | U` and
`A/p^2 = B/p (mod p)`. Three point evaluations suffice, so no polynomial
coefficient extraction and no factorisation over `F_p` is needed. The exact
identities `(np)! = p^n * n! * W(n)` and
`C(ap,bp) * W(b) * W(a-b) = C(a,b) * W(a)`, with `W(n) = prod_{j<n} F(jp)`,
then carry the local expansion to the binomial coefficient. The `a*b*(a-b)`
shape falls out of an integer identity in the cubic power sums.

## Building

Requires Lean 4 and Mathlib at the pinned revision; `lake-manifest.json`,
`lakefile.toml` and `lean-toolchain` are included.

```
lake exe cache get
lake env lean LjunggrenBern.lean
```

A clean build prints only `#print axioms` lines, each listing exactly
`[propext, Classical.choice, Quot.sound]`. Any `sorry` would be reported as
`sorryAx`.

## Repository layout

- `LjunggrenBern.lean` -- full development; `LjunggrenShape.lean`,
  `LjunggrenP4.lean`, `Ljunggren.lean` -- earlier stages, kept for the record
- `base.lean` -- two base lemmas on power sums in `Z/p`
- `proofs/` -- one file per accepted proof body
- `lemmas*.json` -- statements and hints, in generation order
- `loop.py`, `loop_ablate.py` -- generation driver and its ablation variant
- `transcript*.jsonl` -- every logged attempt, including failures
- `verify_*.py`, `explore_*.py` -- numerical checks run before formalizing
- `paper/` -- the paper source and PDF
- `novelty_check.md` -- prior-art search, including sources that could not be read
- `review_responses.md` -- point-by-point responses to review comments

## Method

Two language models were used as instruments, and the division of labour is
reported in full in the paper. A frontier model (Claude Opus) proposed the proof architecture
and wrote all theorem statements, all hints and the driver; a 35-billion-
parameter open-weights model quantized to about three bits per weight
(Qwen4-35B-A3B, UD-IQ3_XXS) generated 52 of the 56 proof bodies in the
generation cohort under compiler feedback, the remaining four being written by
the supervising model after the quantized model exhausted its round budget.
Acceptance was decided by the Lean kernel throughout, never by a model.

`transcript*.jsonl` contains every attempt, successful or not, so the
attribution can be checked rather than taken on trust: `prov2.py` re-derives
the 52-of-56 figure by matching accepted bodies against logged generations.

## Licence

Apache 2.0 for the Lean sources, driver, scripts and run records (`LICENSE`,
`NOTICE`). CC BY 4.0 for everything in `paper/` (`LICENSE-PAPER`).
