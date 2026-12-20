# -*- coding: utf-8 -*-
import json
L = []
def add(name, stmt, hint): L.append({"name": name, "stmt": stmt.strip(), "hint": hint.strip()})
S = u"\u2211"; P = u"\u220f"; N = u"\u2115"; Z = u"\u2124"; Q = u"\u211a"
I = u"\u2208"; D = u"\u2223"; E = u"\u2203"; A_ = u"\u2200"; L_ = u"\u2264"; R = u"\u2192"
AND = u"\u2227"; LA = u"\u27e8"; RA = u"\u27e9"; NOT = u"\u00ac"

add("prod_expand_quad", f"""
theorem prod_expand_quad (n : {N}) :
    {E} A B U : {Z}, (A : {Q}) = (n.factorial : {Q}) * harmonic n {AND}
      ((n.factorial : {Q})) ^ 2 * ({S} k {I} Finset.range n, (1 : {Q}) / ((k : {Q}) + 1) ^ 2)
        = (A : {Q}) ^ 2 - 2 * (B : {Q}) * (n.factorial : {Q}) {AND}
      {A_} x : {Z}, {E} c : {Z}, {P} k {I} Finset.range n, (x + ((k : {Z}) + 1))
        = (n.factorial : {Z}) + A * x + B * x ^ 2 + U * x ^ 3 + c * x ^ 4
""", f"""
This is prod_expand4 with one extra invariant. Same induction, same witnesses:
induction n with
| zero => exact {LA}0, 0, 0, by simp, by simp, fun x => {LA}0, by simp{RA}{RA}
| succ n ih =>
  obtain {LA}A, B, U, hA, hQ, h{RA} := ih
  refine {LA}(n.factorial : {Z}) + (n + 1) * A, A + (n + 1) * B, B + (n + 1) * U, ?_, ?_, ?_{RA}
The first and third goals are proved exactly as in prod_expand4 (copy those proofs).
For the new second goal:
  rw [Finset.sum_range_succ, Nat.factorial_succ]
  push_cast
  have hn : ((n : {Q}) + 1) {u'\u2260'} 0 := by positivity
  field_simp
  linear_combination ((n : {Q}) + 1) ^ 2 * hQ
If that linear_combination fails, try these coefficients in turn:
  ((n : {Q}) + 1) ^ 2 * hQ, then (((n : {Q}) + 1) ^ 2 * (n.factorial : {Q}) ^ 0) * hQ, then hQ.
The identity is (n+1)^2*(A^2 - 2*B*n!) + (n!)^2 = (n! + (n+1)*A)^2 - 2*(A + (n+1)*B)*(n+1)*n!,
which is a ring identity once hQ is used.
""")

add("prod_mp_sub6", f"""
theorem prod_mp_sub6 (p : {N}) [Fact p.Prime] (hp : 5 {L_} p) :
    {E} s t U : {Z}, (p : {Z}) {D} U {AND} (p : {Z}) {D} s - t {AND}
      ({A_} m : {N}, (p : {Z}) ^ 4 {D}
        ({P} k {I} Finset.range (p - 1), ((m : {Z}) * p + (k : {Z}) + 1))
          - (((p - 1).factorial : {Z}) + (p : {Z}) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3))) {AND}
      ({A_} Qv : {Z}, (Qv : {Q}) = (((p - 1).factorial : {Q})) ^ 2
            * ({S} k {I} Finset.range (p - 1), (1 : {Q}) / ((k : {Q}) + 1) ^ 2) {R}
        Qv = (p : {Z}) ^ 4 * s ^ 2 - 2 * (p : {Z}) * t * ((p - 1).factorial : {Z}))
""", f"""
Exactly prod_mp_sub5, but starting from prod_expand_quad and carrying the last conjunct.
obtain {LA}A, B, U, hA, hQ2, h{RA} := prod_expand_quad (p - 1)
Build h3 and obtain s, t', hs, ht from coeffs_dvd, get hU and hst as in prod_mp_sub5
(u_dvd, st_dvd, ab_dvd, refl_rel0, refl_rel1 all apply unchanged), then
refine {LA}s, t', U, hU, hst, fun m => ?_, fun Qv hQv => ?_{RA}
The first goal is prod_mp_sub5's proof verbatim. For the second:
  have : (Qv : {Q}) = ((p : {Q})ggg) := by rw [hQv, hQ2, hs, ht]; push_cast; ring
  exact_mod_cast this
Write that `have` with the right-hand side being
  ((p : {Q}) ^ 4 * (s : {Q}) ^ 2 - 2 * (p : {Q}) * (t' : {Q}) * (((p - 1).factorial : {Q})))
(the literal `ggg` above is a placeholder you must replace with that expression).
Then `exact_mod_cast this` closes the goal.
""")

add("bern_step", f"""
theorem bern_step (p : {N}) [Fact p.Prime] (hp : 5 {L_} p) (s t Qv beta delta : {Z})
    (hQ : Qv = (p : {Z}) ^ 4 * s ^ 2 - 2 * (p : {Z}) * t * ((p - 1).factorial : {Z}))
    (hw : (p : {Z}) {D} ((p - 1).factorial : {Z}) + 1)
    (hG : (p : {Z}) ^ 2 {D} 3 * delta * Qv
        - 2 * (p : {Z}) * beta * ((p - 1).factorial : {Z}) ^ 2) :
    (p : {Z}) {D} 3 * delta * t - beta
""", f"""
Integer algebra only. Substituting hQ into hG and cancelling one p gives
  2 * P * (3*delta*t + beta*P) = p * (3*delta*p^2*s^2 - k),  where P = (p-1)! .
Steps:
obtain {LA}k, hk{RA} := hG
obtain {LA}w, hw'{RA} := hw
have hp0 : ((p : {Z})) {u'\u2260'} 0 := by positivity
have hkey : 2 * ((p - 1).factorial : {Z}) * (3 * delta * t + beta * ((p - 1).factorial : {Z}))
    = (p : {Z}) * (3 * delta * (p : {Z}) ^ 2 * s ^ 2 - k) := by
  apply mul_left_cancel{u'\u2080'} hp0
  rw [hQ] at hk
  linear_combination -hk
have hpp : Prime ((p : {Z})) := Int.coe_nat_prime (Fact.out : p.Prime)
have hdvd : (p : {Z}) {D} 2 * ((p - 1).factorial : {Z})
    * (3 * delta * t + beta * ((p - 1).factorial : {Z})) := {LA}_, hkey{RA}
have hp2 : {NOT} ((p : {Z}) {D} 2) := by
  intro hc; have := Int.le_of_dvd (by norm_num) hc; omega
have hpP : {NOT} ((p : {Z}) {D} ((p - 1).factorial : {Z})) := by
  intro hc
  have : (p : {Z}) {D} 1 := (dvd_add_right hc).mp hw'  -- adjust: hw gives p {D} P + 1
  omega
Then peel the two non-divisors with hpp.dvd_mul and finish by rewriting
P = p * w - 1 from hw' inside `3 * delta * t + beta * P`:
  obtain {LA}c, hc{RA} := (the surviving divisibility)
  exact {LA}c - beta * w, by linear_combination hc - beta * hw'{RA}
If a sign is off, try `linear_combination hk` and `linear_combination hc + beta * hw'`.
For hpP, from hw' : (p-1)! + 1 = p * w you get p {D} (p-1)! {R} p {D} 1; use
`Int.eq_one_of_dvd_one` style reasoning or omega after `have := Int.le_of_dvd`.
""")

add("ljunggren_p4_clean_param", f"""
theorem ljunggren_p4_clean_param (p : {N}) [Fact p.Prime] (hp : 5 {L_} p) (s t U : {Z})
    (hU : (p : {Z}) {D} U) (hst : (p : {Z}) {D} s - t)
    (hkey : {A_} m : {N}, (p : {Z}) ^ 4 {D}
      ({P} k {I} Finset.range (p - 1), ((m : {Z}) * p + (k : {Z}) + 1))
        - (((p - 1).factorial : {Z}) + (p : {Z}) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3)))
    (a b : {N}) (hba : b {L_} a) :
    (p : {Z}) ^ 4 {D} (((a * p).choose (b * p) : {N}) : {Z})
      - ((a.choose b : {N}) : {Z}) * (1 - (p : {Z}) ^ 3 * t * ((a : {Z}) * (b : {Z}) * ((a : {Z}) - (b : {Z}))))
""", f"""
This is ljunggren_p4_shape followed by ljunggren_p4_clean, with s, t, U given rather
than obtained. Steps:
have h1 := ljunggren_p4_param p hp s t U hkey a b hba
have h2 := ljunggren p hp a b hba
have h3 := G_diff_dvd p hp s t U hU hst a b hba
have hsh := shape_algebra (p : {Z}) ((p - 1).factorial : {Z}) ((((a * p).choose (b * p) : {N}) : {Z}))
  ((a.choose b : {N}) : {Z}) ({S} j {I} Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3))
  ({S} j {I} Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))
  ({S} j {I} Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3)) t
  ((a : {Z}) * (b : {Z}) * ((a : {Z}) - (b : {Z}))) h1 h2 h3
have hcop : IsCoprime ((p : {Z}) ^ 4) (((p - 1).factorial : {Z})) := by
  have h := coprime_p_factorial p hp
  have h1' : IsCoprime ((p : {Z})) (((p - 1).factorial : {Z})) :=
    (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
  exact h1'.pow_left
exact clean_algebra (p : {Z}) ((p - 1).factorial : {Z}) ((((a * p).choose (b * p) : {N}) : {Z}))
  ((a.choose b : {N}) : {Z}) t ((a : {Z}) * (b : {Z}) * ((a : {Z}) - (b : {Z}))) hsh (wilson_dvd p) hcop
Nothing else.
""")

add("ljunggren_p4_bernoulli", f"""
theorem ljunggren_p4_bernoulli (p : {N}) [Fact p.Prime] (hp : 5 {L_} p) (Qv beta delta : {Z})
    (hQdef : (Qv : {Q}) = (((p - 1).factorial : {Q})) ^ 2
      * ({S} k {I} Finset.range (p - 1), (1 : {Q}) / ((k : {Q}) + 1) ^ 2))
    (hG : (p : {Z}) ^ 2 {D} 3 * delta * Qv
      - 2 * (p : {Z}) * beta * ((p - 1).factorial : {Z}) ^ 2) :
    {E} t : {Z}, ((p : {Z}) {D} 3 * delta * t - beta) {AND} {A_} a b : {N}, b {L_} a {R}
      (p : {Z}) ^ 4 {D} (((a * p).choose (b * p) : {N}) : {Z})
        - ((a.choose b : {N}) : {Z}) * (1 - (p : {Z}) ^ 3 * t * ((a : {Z}) * (b : {Z}) * ((a : {Z}) - (b : {Z}))))
""", f"""
Assemble. Steps:
obtain {LA}s, t, U, hU, hst, hkey, hQid{RA} := prod_mp_sub6 p hp
refine {LA}t, ?_, fun a b hba => ljunggren_p4_clean_param p hp s t U hU hst hkey a b hba{RA}
exact bern_step p hp s t Qv beta delta (hQid Qv hQdef) (wilson_dvd p) hG
Nothing else.
""")

json.dump(L, open("lemmas_bern.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(len(L), "lemmas:", [l["name"] for l in L])
