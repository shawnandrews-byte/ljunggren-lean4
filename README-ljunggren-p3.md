# Ljunggren's binomial congruence in Lean 4

`Ljunggren.lean` proves, against Mathlib, with no `sorry` and no axioms beyond
`propext`, `Classical.choice`, `Quot.sound`:

| theorem | statement | hypotheses |
|---|---|---|
| `ljunggren` | `(p:ℤ)^3 ∣ C(a*p, b*p) - C(a, b)` | `p` prime, `5 ≤ p`, `b ≤ a` |
| `glaisher_choose` | `(p:ℤ)^3 ∣ C(a*p, p) - a` | `p` prime, `5 ≤ p`, `1 ≤ a` |
| `central_binom_cube` | `(p:ℤ)^3 ∣ C(2*p, p) - 2` | `p` prime, `5 ≤ p` |
| `wolstenholme_choose_int` | `(p:ℤ)^3 ∣ C(2*p-1, p-1) - 1` | `p` prime, `5 ≤ p` |
| `babbage_choose_int` | `(p:ℤ)^2 ∣ C(2*p-1, p-1) - 1` | `p` prime, `3 ≤ p` |
| `wolstenholme_harmonic` | `(p:ℤ)^2 ∣ (harmonic (p-1)).num` | `p` prime, `5 ≤ p` |

Babbage's congruence needs `3 ≤ p`: at `p = 2`, `C(3,1) - 1 = 2` is not divisible by 4.

## Proof route
`F x = ∏ k ∈ [1, p-1], (x + k)` expands as `F x = (p-1)! + a*x + b*x^2 + c*x^3`.
Wolstenholme in harmonic form gives `p^2 ∣ a`; `F (-p) = F 0` (because `p-1` is even)
gives `p ∣ b`. Hence the key lemma `prod_mp_sub`: `F (m*p) ≡ (p-1)! mod p^3` for every
`m`. With `W n = ∏ j < n, F (j*p)` and the exact identity `(n*p)! = p^n * n! * W n`
(`factorial_mul_eq`), cancelling `p^a * b! * (a-b)!` yields the exact identity
`C(a*p, b*p) * (W b * W (a-b)) = C(a, b) * W a` (`choose_mul_W_eq`), and reducing it
mod `p^3` with `W n ≡ (p-1)!^n` gives the theorem.

## Reproduce
- check: `lake env lean Ljunggren.lean` inside a Lean 4 project with Mathlib
  (developed against Lean 4.37 + Mathlib, December 2026)
- numeric cross-check of every statement: `python sanity_ljunggren.py` (needs sympy)
- regenerate proofs with the local model: `python loop.py` (expects an
  OpenAI-compatible endpoint on `127.0.0.1:5001`), then `python assemble.py`
- hint ablation: `python loop_ablate.py --nohint --rounds 4`
- paper numbers and table: `python fill_numbers.py`

## Files
`Ljunggren.lean` assembled proof; `base.lean` two hand-written base lemmas;
`proofs/` one file per accepted proof body; `lemmas.json` every statement with its
hint; `loop.py` the model/Lean loop; `transcript.jsonl` all 189 model attempts with
prompts, replies and Lean output; `transcript_ablate.jsonl` the no-hint ablation;
`paper/` the write-up.

## Provenance
Statements, proof route, hints, driver and the two base lemmas: Claude Opus, directed
by the author. Every one of the 29 accepted proof bodies: Qwen4-35B-A3B quantized to
UD-IQ3_XXS, run locally under KoboldCpp. No proof body was written by a human.
