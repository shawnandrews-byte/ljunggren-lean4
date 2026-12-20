# -*- coding: utf-8 -*-
import json
L = []
def add(name, stmt, hint):
    L.append({"name": name, "stmt": stmt.strip(), "hint": hint.strip()})

add("prod_reflect_shift", u"""
theorem prod_reflect_shift (n : \u2115) (hn : Even n) (x : \u2124) :
    \u220f k \u2208 Finset.range n, (-((n : \u2124) + 1) - x + ((k : \u2124) + 1))
      = \u220f k \u2208 Finset.range n, (x + ((k : \u2124) + 1))
""", u"""
Copy the proof of prod_neg_reflect, carrying the extra x. Steps, in order:
rw [\u2190 Finset.prod_range_reflect]
have h1 : \u220f j \u2208 Finset.range n, (-((n : \u2124) + 1) - x + (((n - 1 - j : \u2115) : \u2124) + 1))
    = \u220f j \u2208 Finset.range n, (-1 : \u2124) * (x + ((j : \u2124) + 1)) := by
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have e : ((n - 1 - j : \u2115) : \u2124) = (n : \u2124) - 1 - (j : \u2124) := by omega
  rw [e]; ring
Then: rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hn.neg_one_pow, one_mul]
Note the reflection is applied to the function k \u21a6 x + (k+1), so after the rewrite the
right-hand side is already the goal's right-hand side. No extra steps.
""")

add("refl_rel0", u"""
theorem refl_rel0 (p : \u2115) [Fact p.Prime] (hp : 5 \u2264 p) (A B U : \u2124)
    (h : \u2200 x : \u2124, \u2203 c : \u2124, \u220f k \u2208 Finset.range (p - 1), (x + ((k : \u2124) + 1))
          = ((p - 1).factorial : \u2124) + A * x + B * x ^ 2 + U * x ^ 3 + c * x ^ 4) :
    \u2203 c : \u2124, A - B * (p : \u2124) + U * (p : \u2124) ^ 2 = c * (p : \u2124) ^ 3
""", u"""
This is the x = -p evaluation, exactly as in coeffs_dvd. Steps:
obtain \u27e8d, hd\u27e9 := h (-(p : \u2124))
have hev : Even (p - 1) := (Fact.out : p.Prime).even_sub_one (by omega)
have hr := prod_neg_reflect (p - 1) hev
have e : ((p - 1 : \u2115) : \u2124) + 1 = p := by omega
rw [e] at hr
rw [hr] at hd
refine \u27e8d, ?_\u27e9
have hp0 : ((p : \u2124)) \u2260 0 := by positivity
apply mul_left_cancel\u2080 hp0
linear_combination -hd
If that linear_combination fails, try `linear_combination hd` instead. Nothing else.
""")

add("refl_rel1", u"""
theorem refl_rel1 (p : \u2115) [Fact p.Prime] (hp : 5 \u2264 p) (A B U : \u2124)
    (h : \u2200 x : \u2124, \u2203 c : \u2124, \u220f k \u2208 Finset.range (p - 1), (x + ((k : \u2124) + 1))
          = ((p - 1).factorial : \u2124) + A * x + B * x ^ 2 + U * x ^ 3 + c * x ^ 4) :
    \u2203 c : \u2124, 3 * A - 3 * B * (p : \u2124) + 9 * U * (p : \u2124) ^ 2 = c * (p : \u2124) ^ 3
""", u"""
This is F(-2p) = F(p), from prod_reflect_shift at x = p. Steps:
obtain \u27e8c1, h1\u27e9 := h (p : \u2124)
obtain \u27e8c2, h2\u27e9 := h (-(2 * (p : \u2124)))
have hev : Even (p - 1) := (Fact.out : p.Prime).even_sub_one (by omega)
have hr := prod_reflect_shift (p - 1) hev (p : \u2124)
have e : ((p - 1 : \u2115) : \u2124) + 1 = p := by omega
rw [e] at hr
have hsh : \u220f k \u2208 Finset.range (p - 1), (-(p : \u2124) - (p : \u2124) + ((k : \u2124) + 1))
    = \u220f k \u2208 Finset.range (p - 1), ((-(2 * (p : \u2124))) + ((k : \u2124) + 1)) :=
  Finset.prod_congr rfl (fun k _ => by ring)
rw [hsh, h2, h1] at hr
refine \u27e8c1 - 16 * c2 + 3 * d, ?_\u27e9  -- there is no d here: use \u27e8c1 - 16 * c2, ?_\u27e9
have hp0 : ((p : \u2124)) \u2260 0 := by positivity
apply mul_left_cancel\u2080 hp0
linear_combination -hr
Use the witness \u27e8c1 - 16 * c2, ?_\u27e9. If the final linear_combination fails, try
`linear_combination hr`. Do not add any other step.
""")

add("u_dvd", u"""
theorem u_dvd (p : \u2115) [Fact p.Prime] (hp : 5 \u2264 p) (A B U : \u2124)
    (h0 : \u2203 c : \u2124, A - B * (p : \u2124) + U * (p : \u2124) ^ 2 = c * (p : \u2124) ^ 3)
    (h1 : \u2203 c : \u2124, 3 * A - 3 * B * (p : \u2124) + 9 * U * (p : \u2124) ^ 2 = c * (p : \u2124) ^ 3) :
    (p : \u2124) \u2223 U
""", u"""
Subtracting 3 * h0 from h1 leaves 6 * U * p^2 = (c1 - 3*c0) * p^3, so p \u2223 6 * U. Steps:
obtain \u27e8c0, hc0\u27e9 := h0
obtain \u27e8c1, hc1\u27e9 := h1
have hp2 : ((p : \u2124)) ^ 2 \u2260 0 := by positivity
have h6 : 6 * U = (p : \u2124) * (c1 - 3 * c0) := by
  apply mul_left_cancel\u2080 hp2
  linear_combination hc1 - 3 * hc0
have hdvd : (p : \u2124) \u2223 6 * U := \u27e8c1 - 3 * c0, h6\u27e9
have hpp : Prime ((p : \u2124)) := Int.coe_nat_prime (Fact.out : p.Prime)
Then split 6 * U = 2 * (3 * U) and use hpp.dvd_mul twice, ruling out p \u2223 2 and p \u2223 3 with
`have := Int.le_of_dvd (by norm_num) hdvd2` and omega (p \u2265 5 makes p \u2223 2 and p \u2223 3 impossible).
Keep the case analysis short; the goal in the surviving case is exactly the hypothesis.
""")

add("ab_dvd", u"""
theorem ab_dvd (p : \u2115) (A B U : \u2124) (hU : (p : \u2124) \u2223 U)
    (h0 : \u2203 c : \u2124, A - B * (p : \u2124) + U * (p : \u2124) ^ 2 = c * (p : \u2124) ^ 3) :
    (p : \u2124) ^ 3 \u2223 A - B * (p : \u2124)
""", u"""
obtain \u27e8c, hc\u27e9 := h0
obtain \u27e8u, hu\u27e9 := hU
exact \u27e8c - u, by rw [hu] at hc; linear_combination hc\u27e9
If that linear_combination fails try `linear_combination hc - ...` variants, or
`subst hu; linarith`-free algebra: the identity is A - B*p = (c - u) * p^3. No other steps.
""")

add("st_dvd", u"""
theorem st_dvd (p : \u2115) (hp : 5 \u2264 p) (A B s t : \u2124)
    (hA : A = (p : \u2124) ^ 2 * s) (hB : B = (p : \u2124) * t)
    (hab : (p : \u2124) ^ 3 \u2223 A - B * (p : \u2124)) :
    (p : \u2124) \u2223 s - t
""", u"""
A - B*p = p^2 * (s - t), so p^3 \u2223 p^2 * (s - t) gives p \u2223 s - t by cancelling p^2. Steps:
obtain \u27e8c, hc\u27e9 := hab
refine \u27e8c, ?_\u27e9
have hp2 : ((p : \u2124)) ^ 2 \u2260 0 := by positivity
apply mul_left_cancel\u2080 hp2
rw [hA, hB] at hc
linear_combination hc
Nothing else.
""")

add("G_closed", u"""
theorem G_closed (s t U : \u2124) (n : \u2115) :
    12 * (\u2211 j \u2208 Finset.range n, (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3))
      = 6 * s * ((n : \u2124) * ((n : \u2124) - 1)) + 2 * t * ((n : \u2124) * ((n : \u2124) - 1) * (2 * (n : \u2124) - 1))
        + 3 * U * ((n : \u2124) * ((n : \u2124) - 1)) ^ 2
""", u"""
Plain induction on n:
induction n with
| zero => simp
| succ n ih => rw [Finset.sum_range_succ]; push_cast; push_cast at ih; linarith [ih]
If linarith does not close it, use `linear_combination ih` after push_cast. No other steps.
""")

add("G_diff", u"""
theorem G_diff (s t U : \u2124) (a b : \u2115) (hba : b \u2264 a) :
    12 * (((\u2211 j \u2208 Finset.range a, (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3))
        - (\u2211 j \u2208 Finset.range b, (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3))
        - (\u2211 j \u2208 Finset.range (a - b), (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3)))
        - t * ((a : \u2124) * (b : \u2124) * ((a : \u2124) - (b : \u2124))))
      = 12 * (b : \u2124) * ((a : \u2124) - (b : \u2124)) * (s - t)
        + 3 * U * (((a : \u2124) * ((a : \u2124) - 1)) ^ 2 - ((b : \u2124) * ((b : \u2124) - 1)) ^ 2
            - (((a : \u2124) - (b : \u2124)) * ((a : \u2124) - (b : \u2124) - 1)) ^ 2)
""", u"""
Rewrite the three sums by G_closed and finish with linear_combination. Steps:
have ha := G_closed s t U a
have hb := G_closed s t U b
have hc := G_closed s t U (a - b)
have e : ((a - b : \u2115) : \u2124) = (a : \u2124) - (b : \u2124) := by
  have : (b : \u2124) \u2264 (a : \u2124) := by exact_mod_cast hba
  push_cast [Nat.cast_sub hba]; ring
rw [e] at hc
linear_combination ha - hb - hc
If `e` gives trouble use `have e : ((a - b : \u2115) : \u2124) = (a : \u2124) - (b : \u2124) := by omega`.
The identity has been checked numerically; only the three rewrites and the
linear_combination are needed.
""")

add("G_diff_dvd", u"""
theorem G_diff_dvd (p : \u2115) [Fact p.Prime] (hp : 5 \u2264 p) (s t U : \u2124)
    (hU : (p : \u2124) \u2223 U) (hst : (p : \u2124) \u2223 s - t) (a b : \u2115) (hba : b \u2264 a) :
    (p : \u2124) \u2223 ((\u2211 j \u2208 Finset.range a, (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3))
        - (\u2211 j \u2208 Finset.range b, (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3))
        - (\u2211 j \u2208 Finset.range (a - b), (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3)))
      - t * ((a : \u2124) * (b : \u2124) * ((a : \u2124) - (b : \u2124)))
""", u"""
By G_diff, p divides 12 times the goal, and p is coprime to 12 because p \u2265 5 is prime.
Steps:
have hid := G_diff s t U a b hba
obtain \u27e8d, hd\u27e9 := hst
obtain \u27e8u, hu\u27e9 := hU
have h12 : (p : \u2124) \u2223 12 * (((\u2211 j \u2208 Finset.range a, (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3))
        - (\u2211 j \u2208 Finset.range b, (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3))
        - (\u2211 j \u2208 Finset.range (a - b), (s * (j : \u2124) + t * (j : \u2124) ^ 2 + U * (j : \u2124) ^ 3)))
        - t * ((a : \u2124) * (b : \u2124) * ((a : \u2124) - (b : \u2124)))) := by
  rw [hid, hd, hu]
  exact \u27e812 * (b : \u2124) * ((a : \u2124) - (b : \u2124)) * d
      + 3 * u * (((a : \u2124) * ((a : \u2124) - 1)) ^ 2 - ((b : \u2124) * ((b : \u2124) - 1)) ^ 2
          - (((a : \u2124) - (b : \u2124)) * ((a : \u2124) - (b : \u2124) - 1)) ^ 2), by ring\u27e9
have hpp : Prime ((p : \u2124)) := Int.coe_nat_prime (Fact.out : p.Prime)
Then from h12 use hpp.dvd_mul: either p \u2223 12, which contradicts p \u2265 5 via
`Int.le_of_dvd (by norm_num)` and omega together with p \u2223 12 forcing p \u2264 12 and
primality (use `interval_cases` only if needed), or p divides the goal, which is the goal.
A shorter route: `rcases (hpp.dvd_mul.mp h12) with h | h` and dispose of the first case
with `have := Int.le_of_dvd (by norm_num) h; omega` only if p \u2223 12 implies p \u2264 12; p is
prime and \u2265 5 so p \u2208 {5,7,11} would still divide 12 only if p \u2223 12 is false - derive
False from `Int.eq_one_of_dvd_one` is wrong here; instead use
`have h2 : \u00ac ((p : \u2124) \u2223 12) := by intro hc; have := Int.le_of_dvd (by norm_num) hc;
 have hd12 : (p : \u2115) \u2223 12 := by exact_mod_cast hc; interval_cases p <;> omega`.
""")

add("shape_algebra", u"""
theorem shape_algebra (q Pf X Y Gb Gc Ga t m : \u2124)
    (h1 : q ^ 4 \u2223 X * (Pf + q ^ 3 * (Gb + Gc)) - Y * (Pf + q ^ 3 * Ga))
    (h2 : q ^ 3 \u2223 X - Y)
    (h3 : q \u2223 Ga - Gb - Gc - t * m) :
    q ^ 4 \u2223 (X - Y) * Pf - q ^ 3 * Y * t * m
""", u"""
Pure ring algebra over atoms. Steps:
obtain \u27e8k, hk\u27e9 := h1
obtain \u27e8d, hd\u27e9 := h2
obtain \u27e8e, he\u27e9 := h3
refine \u27e8k + Y * e - q ^ 2 * d * (Gb + Gc), ?_\u27e9
linear_combination hk + q ^ 3 * Y * he - q ^ 3 * (Gb + Gc) * hd
If that fails, try these in turn (only the coefficients differ):
first
| linear_combination hk + q ^ 3 * Y * he - q ^ 3 * (Gb + Gc) * hd
| linear_combination hk - q ^ 3 * Y * he + q ^ 3 * (Gb + Gc) * hd
| linear_combination hk + q ^ 3 * Y * he + q ^ 3 * (Gb + Gc) * hd
Do not introduce casts or any other lemma.
""")

add("clean_algebra", u"""
theorem clean_algebra (q Pf X Y t m : \u2124)
    (hs : q ^ 4 \u2223 (X - Y) * Pf - q ^ 3 * Y * t * m)
    (hw : q \u2223 Pf + 1)
    (hcop : IsCoprime (q ^ 4) Pf) :
    q ^ 4 \u2223 X - Y * (1 - q ^ 3 * t * m)
""", u"""
Show q^4 divides the goal multiplied by Pf, then cancel Pf. Steps:
obtain \u27e8k, hk\u27e9 := hs
obtain \u27e8w, hw'\u27e9 := hw
have hmul : q ^ 4 \u2223 (X - Y * (1 - q ^ 3 * t * m)) * Pf := by
  refine \u27e8k + Y * t * m * w, ?_\u27e9
  linear_combination hk + q ^ 3 * Y * t * m * hw'
exact hcop.dvd_of_dvd_mul_right hmul
If the linear_combination fails, try `linear_combination hk - q ^ 3 * Y * t * m * hw'`.
""")

add("wilson_dvd", u"""
theorem wilson_dvd (p : \u2115) [Fact p.Prime] :
    (p : \u2124) \u2223 ((p - 1).factorial : \u2124) + 1
""", u"""
Wilson's theorem. Steps:
rw [\u2190 ZMod.intCast_zmod_eq_zero_iff_dvd]
push_cast
rw [ZMod.wilsons_lemma]
ring
If push_cast leaves a Nat.factorial cast, use
`have := ZMod.wilsons_lemma p` and `simp [this]` to finish.
""")

add("prod_mp_sub5", u"""
theorem prod_mp_sub5 (p : \u2115) [Fact p.Prime] (hp : 5 \u2264 p) :
    \u2203 s t U : \u2124, (p : \u2124) \u2223 U \u2227 (p : \u2124) \u2223 s - t \u2227 \u2200 m : \u2115, (p : \u2124) ^ 4 \u2223
      (\u220f k \u2208 Finset.range (p - 1), ((m : \u2124) * p + (k : \u2124) + 1))
        - (((p - 1).factorial : \u2124) + (p : \u2124) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3))
""", u"""
Same as prod_mp_sub4, with the two new facts added. Steps:
obtain \u27e8A, B, U, hA, h\u27e9 := prod_expand4 (p - 1)
have h3 : \u2200 x : \u2124, \u2203 c : \u2124, \u220f k \u2208 Finset.range (p - 1), (x + ((k : \u2124) + 1)) =
    ((p - 1).factorial : \u2124) + A * x + B * x ^ 2 + c * x ^ 3 := by
  intro x
  obtain \u27e8c, hc\u27e9 := h x
  exact \u27e8U + c * x, by rw [hc]; ring\u27e9
obtain \u27e8s, t', hs, ht\u27e9 := coeffs_dvd p hp A B hA h3
have hU : (p : \u2124) \u2223 U := u_dvd p hp A B U (refl_rel0 p hp A B U h) (refl_rel1 p hp A B U h)
have hst : (p : \u2124) \u2223 s - t' :=
  st_dvd p hp A B s t' hs ht (ab_dvd p A B U hU (refl_rel0 p hp A B U h))
refine \u27e8s, t', U, hU, hst, fun m => ?_\u27e9
Then finish exactly as prod_mp_sub4 does: obtain \u27e8c, hc\u27e9 := h ((m : \u2124) * p), the
Finset.prod_congr reshaping lemma hsh, rw [hsh, hc, hs, ht], exact \u27e8c * m ^ 4, by ring\u27e9.
""")

add("ljunggren_p4_param", u"""
theorem ljunggren_p4_param (p : \u2115) [Fact p.Prime] (hp : 5 \u2264 p) (s t U : \u2124)
    (hkey : \u2200 m : \u2115, (p : \u2124) ^ 4 \u2223
      (\u220f k \u2208 Finset.range (p - 1), ((m : \u2124) * p + (k : \u2124) + 1))
        - (((p - 1).factorial : \u2124) + (p : \u2124) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3)))
    (a b : \u2115) (hba : b \u2264 a) :
    (p : \u2124) ^ 4 \u2223 (((a * p).choose (b * p) : \u2115) : \u2124)
        * (((p - 1).factorial : \u2124) + (p : \u2124) ^ 3 * ((\u2211 j \u2208 Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3)) + (\u2211 j \u2208 Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))))
      - ((a.choose b : \u2115) : \u2124) * (((p - 1).factorial : \u2124) + (p : \u2124) ^ 3 * (\u2211 j \u2208 Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3)))
""", u"""
This is the body of ljunggren_p4 with s, t, U given instead of obtained. Steps:
have hmul := ljunggren_p4_mul p hp s t U hkey a b hba
have h2 : IsCoprime ((p : \u2124) ^ 4) (((p - 1).factorial : \u2124)) := by
  have h := coprime_p_factorial p hp
  have h1 : IsCoprime ((p : \u2124)) (((p - 1).factorial : \u2124)) :=
    (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
  exact h1.pow_left
exact (h2.pow_right).dvd_of_dvd_mul_right hmul
Nothing else.
""")

add("ljunggren_p4_shape", u"""
theorem ljunggren_p4_shape (p : \u2115) [Fact p.Prime] (hp : 5 \u2264 p) :
    \u2203 t : \u2124, \u2200 a b : \u2115, b \u2264 a \u2192
      (p : \u2124) ^ 4 \u2223 ((((a * p).choose (b * p) : \u2115) : \u2124) - ((a.choose b : \u2115) : \u2124)) * ((p - 1).factorial : \u2124)
        - (p : \u2124) ^ 3 * ((a.choose b : \u2115) : \u2124) * t * ((a : \u2124) * (b : \u2124) * ((a : \u2124) - (b : \u2124)))
""", u"""
Instantiate shape_algebra. Steps:
obtain \u27e8s, t, U, hU, hst, hkey\u27e9 := prod_mp_sub5 p hp
refine \u27e8t, fun a b hba => ?_\u27e9
have h1 := ljunggren_p4_param p hp s t U hkey a b hba
have h2 := ljunggren p hp a b hba
have h3 := G_diff_dvd p hp s t U hU hst a b hba
exact shape_algebra (p : \u2124) ((p - 1).factorial : \u2124) (((a * p).choose (b * p) : \u2115) : \u2124)
  ((a.choose b : \u2115) : \u2124) (\u2211 j \u2208 Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3))
  (\u2211 j \u2208 Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))
  (\u2211 j \u2208 Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3)) t
  ((a : \u2124) * (b : \u2124) * ((a : \u2124) - (b : \u2124))) h1 h2 h3
If the final `exact` complains that h3 has the subtraction associated differently, insert
`have h3' : ... := by linarith [h3]` is not available for dvd: instead reshape with
`have h3' := h3` and `ring_nf at h3' \u22a2`. Keep everything else unchanged.
""")

add("ljunggren_p4_clean", u"""
theorem ljunggren_p4_clean (p : \u2115) [Fact p.Prime] (hp : 5 \u2264 p) :
    \u2203 t : \u2124, \u2200 a b : \u2115, b \u2264 a \u2192
      (p : \u2124) ^ 4 \u2223 (((a * p).choose (b * p) : \u2115) : \u2124)
        - ((a.choose b : \u2115) : \u2124) * (1 - (p : \u2124) ^ 3 * t * ((a : \u2124) * (b : \u2124) * ((a : \u2124) - (b : \u2124))))
""", u"""
Divide the shape by (p-1)! using clean_algebra. Steps:
obtain \u27e8t, hsh\u27e9 := ljunggren_p4_shape p hp
refine \u27e8t, fun a b hba => ?_\u27e9
have hcop : IsCoprime ((p : \u2124) ^ 4) (((p - 1).factorial : \u2124)) := by
  have h := coprime_p_factorial p hp
  have h1 : IsCoprime ((p : \u2124)) (((p - 1).factorial : \u2124)) :=
    (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
  exact h1.pow_left
exact clean_algebra (p : \u2124) ((p - 1).factorial : \u2124) (((a * p).choose (b * p) : \u2115) : \u2124)
  ((a.choose b : \u2115) : \u2124) t ((a : \u2124) * (b : \u2124) * ((a : \u2124) - (b : \u2124)))
  (hsh a b hba) (wilson_dvd p) hcop
Nothing else.
""")

json.dump(L, open("lemmas_shape.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print(len(L), "lemmas written")
for l in L: print(" ", l["name"])
