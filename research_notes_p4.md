# Research notes: extending the method one p-adic order (mod p^4)

Date: 2026-12-19. Status of each claim is labelled `numeric` / `symbolic` / `formal`
per the mathlab evidence rules. Nothing here is proved in Lean yet.

## Setting

`F(x) = prod_{k=1}^{p-1} (x + k)`, `P = (p-1)!`, `W(n) = prod_{j<n} F(j p)`.
Expanding `F` in powers of `x`:

    F(x) = P + A x + B x^2 + U x^3 + O(x^4),   A = e_{p-2}, B = e_{p-3}, U = e_{p-4}

with `e_i` the elementary symmetric functions of `1, ..., p-1`. Already proved
formally (Ljunggren.lean): `p^2 | A` (Wolstenholme, harmonic form) and `p | B`.
Write `s = A / p^2`, `t = B / p`, and set

    G(n) = sum_{j<n} ( s j + t j^2 + U j^3 ).

## Claim C1 (the formalizable mod p^4 statement) — evidence: numeric

For every prime `p >= 5` and all `a >= b >= 0`, with `c = a - b`:

    p^4  |  C(ap, bp) * ( P + p^3 * (G b + G c) )  -  C(a, b) * ( P + p^3 * G a )

Checked: all 572 pairs with `p` in 5..47, `a <= 8`, `0 <= b <= a`, no failure
(`verify_p4_law.py`). This is the exact analogue, one order up, of the identity that
carries the mod p^3 proof: at order p^3 the two bracketed factors are just `P`, and the
statement degenerates to `C(ap,bp) ≡ C(a,b)`.

Why it should be provable by the same route: the key lemma generalises to

    F(m p) ≡ P + p^3 * ( s m + t m^2 + U m^3 )   (mod p^4)        [C1a]

(immediately from the expansion, `p^2 | A`, `p | B`, and the fact that every term of
order `x^4` and beyond contributes `m^4 p^4`), and the product over `j < n` of these
gives

    W(n) ≡ P^n + p^3 * P^(n-1) * G(n)   (mod p^4)                 [C1b]

because the cross terms carry `p^6`. Feeding C1b into the already-formalized exact
identity `C(ap,bp) * W(b) * W(c) = C(a,b) * W(a)` and cancelling the unit `P^(a-1)`
gives C1.

## Claim C2 (the classical Bernoulli form) — evidence: numeric

    C(ap, bp) ≡ C(a, b) * ( 1 - (1/3) * a*b*(a-b) * p^3 * B_{p-3} )   (mod p^4)

with `B_{p-3}` read as a p-adic integer (`p` does not divide its denominator for
`p >= 5`) and sympy's `bernoulli` convention. Same 572 cases, no failure. Note the
constant: with this convention it is `-1/3`, not the `-2/3` that appears in some
statements of the Jacobsthal/Ljunggren refinement; the discrepancy is a normalization
of `B_{p-3}` (sympy `bernoulli` vs `bernoulli'`, and the sign convention for the index
`p-3`), not a disagreement about the arithmetic. Resolve against Meštrović's survey
(arXiv:1111.3057) before putting C2 in a paper.

## Universality (why the defect looks like `a b (a-b)`) — evidence: numeric

Define `K_p` by `C(ap,bp) - C(a,b) ≡ C(a,b) * a*b*(a-b) * p^3 * K_p (mod p^4)`.
For every `p` in 5..59, a single `K_p` fits every `(a, b)` with `a <= 7` and
`abc`, `C(a,b)` invertible mod `p` (`explore_p4.py`). Empirically
`K_p ≡ -B_{p-3} / 3 (mod p)`, which is C2 again.

Structurally this comes from the sums in `G`: with `a = b + c`,

    sum_{j<a} j      - sum_{j<b} j      - sum_{j<c} j      = b c
    sum_{j<a} j^2    - sum_{j<b} j^2    - sum_{j<c} j^2    = b c (a - 1)
    sum_{j<a} j^3    - sum_{j<b} j^3    - sum_{j<c} j^3    = b c (2b^2+3bc-3b+2c^2-3c+1)/2

(SymPy, `sym_p6.py`; evidence: symbolic). With `a = b + c` the third line's bracket is
`2a^2 - bc - 3a + 1`, so

    G a - G b - G c = b c * ( U (2a^2 - b c - 3a + 1) + 2 t (a-1) + 2 s ) / 2.

The gap is now closed, by four congruences checked for every prime in 5..59
(`verify_st.py`; evidence: numeric, and the first is immediate from
`prod_{k=1}^{p-1}(x+k) = x^(p-1) - 1` in `F_p[x]`):

1. `p | U`, i.e. `p | e_{p-4}`  (indeed `p | e_i` for all `1 <= i <= p-2`)
2. `s = t (mod p)`, i.e. `e_{p-2}/p^2 = e_{p-3}/p (mod p)`
3. `K_p = -t (mod p)`
4. `3 * e_{p-3}/p = B_{p-3} (mod p)`  (a Glaisher-type congruence)

Given 1, the `U` part of the bracket drops mod `p`, leaving `t(a-1) + s`, and by 2 this
is `t*a (mod p)`: exactly the missing factor `a`. So the defect is
`C(a,b) * a b (a-b) * p^3 * K_p` with `K_p = -t = -e_{p-3}/p (mod p)`, and 3 and 4
together give C2. The chain C1 -> universality -> C2 is therefore: an exact identity,
plus congruences 1 and 2 for the shape, plus congruence 4 for the Bernoulli name.
Congruences 1 and 2 are the two new formal obligations; 4 is the hard one (Voronoi).

## Formalization plan

| step | statement | difficulty |
|---|---|---|
| P1 | quartic expansion: `F x = P + A x + B x^2 + U x^3 + c x^4` with `A, B, U` independent of `x` | medium: same induction as `prod_expand`, one more coefficient |
| P2 | `p^2 | A`, `p | B` | done (`coeffs_dvd`) |
| P3 | C1a: `F (m p) ≡ P + p^3 (s m + t m^2 + U m^3) mod p^4` | easy given P1 |
| P4 | C1b: `W n ≡ P^n + p^3 P^(n-1) G n mod p^4` | medium: induction, cross terms are `p^6` |
| P5 | C1 | easy given P4 and the existing `choose_mul_W_eq` |
| P6 | `G a - G b - G c = b c (...)`, hence the `a b (a-b)` shape | medium, needs the cubic sum identity |
| P7 | C2 (Bernoulli identification) | hard: needs Voronoi-type congruences; Mathlib has `bernoulli` but not the needed congruences |

P1-P5 reuse the existing architecture and are the natural next deliverable: they give
a formal mod p^4 refinement with no Bernoulli numbers at all. P6 is worth doing because
it is what makes the refinement recognisable as the classical one. P7 is out of scope
for now and should be stated as a numerically supported conjecture, not a result.

## Scripts (all in this run directory)

- `explore_p4.py` — universality of `K_p` in `(a,b)`, and the Bernoulli comparison
- `explore_p4b.py` — fit of `K_p` against `B_{p-3}`, first test of the C1 identity
- `verify_p4_law.py` — exhaustive check of C1 and C2 (572 cases each)

## 2026-12-19: reducing the Bernoulli identification to one classical congruence

Goal: `3*t_p = B_(p-3) mod p`, where `t_p = e_(p-3)/p`. Mathlib inventory checked first:
it HAS von Staudt-Clausen (`vonStaudt_clausen`, `padicValRat_bernoulli`,
`not_sq_dvd_den_bernoulli`), Faulhaber (`sum_range_pow`) and `bernoulli_eq_zero_of_odd`;
it has NO Kummer congruence. Kummer is what the identification needs, so the gap cannot
be closed outright. What can be done is reduce it to a single named input.

Exact algebra (symbolic, verified `verify_bern.py` for p = 5..59):
- `e_(p-1-k)(1..p-1) = P * e_k(1/1,...,1/(p-1))` with `P = (p-1)!`, so for k = 2
  `2*B = P*(H^2 - H2)` with `H = H_(p-1)`, `H2 = sum_{k=1}^{p-1} 1/k^2`.
- `Q := P^2 * H2` is an integer (each term is `(P/k)^2`), and
  **`Q = A^2 - 2*B*P`** exactly, where `A = e_(p-2)`, `B = e_(p-3)`.
  (Because `P*H = A`, so `P^2*H^2 = A^2`.)
- With `A = p^2*s`, `B = p*t`: `Q = p^4*s^2 - 2*p*t*P`.

Integer form of the one missing input (Glaisher's congruence
`H2 = (2/3)*p*B_(p-3) mod p^2`), with `B_(p-3) = beta/delta` in lowest terms, `p` not
dividing `delta`:
  **(G)  p^2 | 3*delta*Q - 2*p*beta*P^2**        [numeric: holds for p = 5..59]
Dividing by the unit `3*delta*P^2` recovers Glaisher, so (G) is a faithful encoding.

Derivation of the target from (G), pure integer arithmetic:
  3*delta*(p^4*s^2 - 2*p*t*P) - 2*p*beta*P^2 = p^2*k
  => (divide by p)  3*delta*p^3*s^2 - 6*delta*t*P - 2*beta*P^2 = p*k
  => mod p:  2*P*(3*delta*t + beta*P) = 0;  p does not divide 2 or P
  => p | 3*delta*t + beta*P;  Wilson gives P = -1 mod p
  => p | 3*delta*t - beta.                                    [= the target]

So the conjecture `3*t_p = B_(p-3) mod p` is now exactly as strong as Glaisher's
congruence and nothing more. Formalized as a conditional theorem taking (G) as a
hypothesis (`ljunggren_p4_bernoulli`), so the Bernoulli form of the main theorem
follows from one classical input that Mathlib is missing, not from a vague gap.

Why Kummer is unavoidable for (G) itself: the standard proof writes
`1/k^2 = k^(p^2-p-2) mod p^2` (Euler), applies Faulhaber, and then needs
`B_m/m = B_(p-3)/(p-3) mod p` for `m = p^2-p-2 = p-3 mod (p-1)`, which is Kummer.
Faulhaber alone gives only `sum_{k<p} k^(p-3) = p*B_(p-3) mod p^2` (checkable, and a
reasonable Mathlib contribution in its own right), which does not reach H2.
