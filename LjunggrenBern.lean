import Mathlib
open Finset

theorem sum_sq_zmod (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ x : ZMod p, x ^ 2 = 0 := by
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card]; omega

theorem sum_inv_sq_zmod (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := by
  rw [← sum_sq_zmod p hp]
  exact Fintype.sum_bijective _ (inv_involutive (G := ZMod p)).bijective
    (fun x => (x⁻¹) ^ 2) (fun x => x ^ 2) (fun x => rfl)

theorem sum_range_cast_zmod (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) :
    ∑ k ∈ Finset.range p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
  apply Finset.sum_nbij' (fun k : ℕ => (k : ZMod p)) (fun x : ZMod p => x.val)
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact Finset.mem_univ _
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact ZMod.val_cast_of_lt hk
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro k _
    rfl

theorem sum_inv_sq_Ico (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ ^ 2 = 0 := by
  have h1 : ∑ k ∈ Finset.range p, ((k : ZMod p))⁻¹ ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 :=
    sum_range_cast_zmod p (fun x => (x⁻¹) ^ 2)
  have h2 : ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := sum_inv_sq_zmod p hp
  have h3 : ∑ k ∈ Finset.range p, ((k : ZMod p))⁻¹ ^ 2 = 0 := by rw [h1, h2]
  have h4 : (1 : ℕ) ≤ p := by omega
  have h5 : ∑ k ∈ Finset.range 1, ((k : ZMod p))⁻¹ ^ 2 = 0 := by
    simp
  have h6 : ∑ k ∈ Finset.range 1, ((k : ZMod p))⁻¹ ^ 2 + ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ ^ 2 =
      ∑ k ∈ Finset.range p, ((k : ZMod p))⁻¹ ^ 2 :=
    Finset.sum_range_add_sum_Ico _ h4
  rw [h5] at h6
  simp only [zero_add] at h6
  rw [h6, h3]

theorem sum_inv_mul_inv_sub_Ico (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ * (((p - k : ℕ) : ZMod p))⁻¹ = 0 := by
  have h_main : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ * (((p - k : ℕ) : ZMod p))⁻¹ =
      ∑ k ∈ Finset.Ico 1 p, -(((k : ZMod p))⁻¹ ^ 2) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk2 : k < p := (Finset.mem_Ico.mp hk).2
    have hsub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      have : (p : ZMod p) = 0 := ZMod.natCast_self p
      have : ((p - k : ℕ) : ZMod p) = (p : ZMod p) - (k : ZMod p) := by
        rw [Nat.cast_sub (by omega : k ≤ p)]
      rw [this, ZMod.natCast_self p, zero_sub]
    rw [hsub]
    have hinv : (-(k : ZMod p))⁻¹ = -((k : ZMod p))⁻¹ := by
      rw [neg_inv]
    rw [hinv]
    ring
  rw [h_main]
  rw [Finset.sum_neg_distrib]
  rw [sum_inv_sq_Ico p hp]
  simp

theorem cast_factorial_div (p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hk2 : k < p) :
    (((p - 1).factorial / k : ℕ) : ZMod p) = ((p - 1).factorial : ZMod p) * ((k : ZMod p))⁻¹ := by
  have hk_dvd : k ∣ (p - 1).factorial := Nat.dvd_factorial hk1 (by omega)
  obtain ⟨c, hc⟩ := hk_dvd
  have hdiv : (p - 1).factorial / k = c := by
    rw [hc, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
  have hk_ne_zero : (k : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have : p ≤ k := Nat.le_of_dvd (by omega) h
    omega
  rw [hdiv]
  have h1 : (c : ZMod p) * (k : ZMod p) = ((p - 1).factorial : ZMod p) := by
    rw [← Nat.cast_mul, hc, Nat.mul_comm]
  have h2 : (c : ZMod p) = ((p - 1).factorial : ZMod p) * ((k : ZMod p))⁻¹ := by
    field_simp [hk_ne_zero]
    exact h1
  exact h2

theorem dvd_pair_sum (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    p ∣ ∑ k ∈ Finset.Ico 1 p, ((p - 1).factorial / k) * ((p - 1).factorial / (p - k)) := by
  have h1 : ((∑ k ∈ Finset.Ico 1 p, ((p - 1).factorial / k) * ((p - 1).factorial / (p - k)) : ℕ) : ZMod p) = 0 := by
    push_cast
    have h2 : ∀ k ∈ Finset.Ico 1 p,
        (((p - 1).factorial / k : ℕ) : ZMod p) * (((p - 1).factorial / (p - k) : ℕ) : ZMod p)
        = ((p - 1).factorial : ZMod p) * ((k : ZMod p))⁻¹ * (((p - 1).factorial : ZMod p) * (((p - k : ℕ) : ZMod p))⁻¹) := by
      intro k hk
      have hk1 : 1 ≤ k := Finset.mem_Ico.mp hk |>.1
      have hk2 : k < p := Finset.mem_Ico.mp hk |>.2
      have hpk1 : 1 ≤ (p - k : ℕ) := by omega
      have hpk2 : (p - k : ℕ) < p := by omega
      rw [cast_factorial_div p k hk1 hk2, cast_factorial_div p (p - k) hpk1 hpk2]
    rw [Finset.sum_congr rfl h2]
    have h3 : ∀ k ∈ Finset.Ico 1 p,
        ((p - 1).factorial : ZMod p) * ((k : ZMod p))⁻¹ * (((p - 1).factorial : ZMod p) * (((p - k : ℕ) : ZMod p))⁻¹)
        = ((p - 1).factorial : ZMod p) * ((p - 1).factorial : ZMod p) * (((k : ZMod p))⁻¹ * (((p - k : ℕ) : ZMod p))⁻¹) := by
      intro k _
      ring
    rw [Finset.sum_congr rfl h3]
    rw [← Finset.mul_sum]
    rw [sum_inv_mul_inv_sub_Ico p hp]
    ring
  have h2 : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [← ZMod.natCast_eq_zero_iff]
  exact h1

theorem harmonic_eq_sum_Ico (p : ℕ) (hp : 1 ≤ p) :
    harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  have h : Finset.Icc 1 (p - 1) = Finset.Ico 1 p := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h]

theorem sum_inv_reflect (p : ℕ) :
    ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ = ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ℚ)⁻¹ := by
  apply Finset.sum_nbij' (fun k => p - k) (fun k => p - k)
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    show p - (p - k) = k
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    show p - (p - k) = k
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    have h : p - (p - k) = k := by omega
    simp only [h]

theorem two_mul_harmonic (p : ℕ) (hp : 1 ≤ p) :
    2 * harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, (p : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)) := by
  have h1 : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ := harmonic_eq_sum_Ico p hp
  have h2 : ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ = ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ℚ)⁻¹ := sum_inv_reflect p
  have h3 : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ℚ)⁻¹ := h1.trans h2
  have h4 : 2 * harmonic (p - 1) = harmonic (p - 1) + harmonic (p - 1) := by ring
  rw [h4, congrArg₂ (· + ·) h1 h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Ico] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk1
  have hsub_le : k ≤ p := by omega
  have hs : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := by
    rw [Nat.cast_sub hsub_le]
  have hpk : (p : ℚ) - (k : ℚ) ≠ 0 := by
    rw [← hs]
    have : (p - k : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  have hsum : ((p - k : ℕ) : ℚ) + (k : ℚ) = (p : ℚ) := by
    rw [hs]; ring
  field_simp [hk0, hpk]
  rw [← hsum]

theorem factorial_sq_mul_harmonic (p : ℕ) (hp : 1 ≤ p) :
    (2 * ((p - 1).factorial : ℚ) ^ 2) * harmonic (p - 1) =
      (p : ℚ) * ((∑ k ∈ Finset.Ico 1 p, ((p - 1).factorial / k) * ((p - 1).factorial / (p - k)) : ℕ) : ℚ) := by
  have h1 : 2 * ((p - 1).factorial : ℚ) ^ 2 * harmonic (p - 1) =
      ((p - 1).factorial : ℚ) ^ 2 * (2 * harmonic (p - 1)) := by ring
  rw [h1, two_mul_harmonic p hp, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Ico] at hk
  have hk1 : 1 ≤ k := hk.1
  have hk2 : k < p := hk.2
  have hp1 : 1 ≤ p - k := by omega
  have hkp : p - k ≤ p := by omega
  have hdvd1 : k ∣ (p - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hdvd2 : (p - k) ∣ (p - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hne1 : (k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk1
  have hne2 : ((p - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0 < p - k)
  rw [Nat.cast_mul, Nat.cast_div hdvd1 (by exact_mod_cast (Nat.ne_of_gt hk1)),
    Nat.cast_div hdvd2 (by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < p - k)))]
  ring

theorem dvd_num_of_mul_eq (q : ℚ) (D n t : ℤ) (h : (D : ℚ) * q = (n : ℚ) * (t : ℚ)) (hc : IsCoprime n D) :
    n ∣ q.num := by
  have h1 : (D : ℚ) * q.num = (n : ℚ) * (t : ℚ) * q.den := by
    have h2 : (D : ℚ) * (q * q.den) = (n : ℚ) * (t : ℚ) * q.den := by
      rw [← mul_assoc, h, mul_assoc]
    have h3 : q * q.den = q.num := by
      exact_mod_cast Rat.mul_den_eq_num q
    rw [h3] at h2
    exact h2
  have h4 : D * q.num = n * t * q.den := by exact_mod_cast h1
  have h5 : n ∣ D * q.num := by
    rw [h4]
    exact ⟨t * q.den, by ring⟩
  exact hc.dvd_of_dvd_mul_left h5

theorem coprime_sq_two_factorial (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    IsCoprime ((p : ℤ) ^ 2) (2 * ((p - 1).factorial : ℤ) ^ 2) := by
  have hprime : p.Prime := Fact.out
  have h2 : Nat.Coprime p 2 :=
    (Nat.Prime.coprime_iff_not_dvd hprime).mpr (by
      intro h; have := Nat.le_of_dvd (by omega) h; omega)
  have hF : Nat.Coprime p (p - 1).factorial :=
    (Nat.Prime.coprime_iff_not_dvd hprime).mpr (by
      intro h; have := hprime.dvd_factorial.mp h; omega)
  have h1 : IsCoprime (p : ℤ) (2 : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast h2)
  have h2' : IsCoprime (p : ℤ) ((p - 1).factorial : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hF)
  exact IsCoprime.pow_left (IsCoprime.mul_right h1 (IsCoprime.pow_right h2'))

theorem harmonic_key (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ t : ℤ, ((2 * ((p - 1).factorial : ℤ) ^ 2 : ℤ) : ℚ) * harmonic (p - 1) = (((p : ℤ) ^ 2 : ℤ) : ℚ) * (t : ℚ) := by
  obtain ⟨t, ht⟩ := dvd_pair_sum p hp
  have h := factorial_sq_mul_harmonic p (by omega)
  rw [ht] at h
  refine ⟨(t : ℤ), ?_⟩
  push_cast at h ⊢
  rw [h]; ring

theorem wolstenholme_harmonic (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℤ) ^ 2 ∣ (harmonic (p - 1)).num := by
  obtain ⟨t, ht⟩ := harmonic_key p hp
  exact dvd_num_of_mul_eq _ _ _ t ht (coprime_sq_two_factorial p hp)

theorem prod_expand (n : ℕ) :
    ∃ a b : ℤ, (a : ℚ) = (n.factorial : ℚ) * harmonic n ∧
      ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range n, (x + ((k : ℤ) + 1)) = (n.factorial : ℤ) + a * x + b * x ^ 2 + c * x ^ 3 := by
  induction n with
  | zero => exact ⟨0, 0, by simp, fun x => ⟨0, by simp⟩⟩
  | succ n ih =>
    obtain ⟨a, b, ha, h⟩ := ih
    refine ⟨(n.factorial : ℤ) + (n + 1) * a, a + (n + 1) * b, ?_, ?_⟩
    · push_cast
      rw [ha, harmonic_succ, Nat.factorial_succ]
      push_cast
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · intro x
      obtain ⟨c, hc⟩ := h x
      refine ⟨b + (n + 1) * c + x * c, ?_⟩
      rw [Finset.prod_range_succ, hc, Nat.factorial_succ]
      push_cast
      ring

theorem prod_neg_reflect (n : ℕ) (hn : Even n) :
    ∏ k ∈ Finset.range n, (-((n : ℤ) + 1) + ((k : ℤ) + 1)) = (n.factorial : ℤ) := by
  rw [← Finset.prod_range_reflect]
  have h1 : ∏ j ∈ Finset.range n, (-((n : ℤ) + 1) + (((n - 1 - j : ℕ) : ℤ) + 1)) =
      ∏ j ∈ Finset.range n, (-1 : ℤ) * ((j : ℤ) + 1) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have e : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by omega
    rw [e]
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hn.neg_one_pow, one_mul]
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rfl

theorem sq_dvd_linear_coeff (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a : ℤ)
    (ha : (a : ℚ) = ((p - 1).factorial : ℚ) * harmonic (p - 1)) : (p : ℤ) ^ 2 ∣ a := by
  obtain ⟨t, ht⟩ := harmonic_key p hp
  have h : (2 * ((p - 1).factorial : ℤ) ^ 2) * a = (p : ℤ) ^ 2 * (t * ((p - 1).factorial : ℤ)) := by
    have h' : (((2 * ((p - 1).factorial : ℤ) ^ 2) * a : ℤ) : ℚ) =
        (((p : ℤ) ^ 2 * (t * ((p - 1).factorial : ℤ)) : ℤ) : ℚ) := by
      push_cast at ht ⊢
      rw [ha]
      linear_combination ((p - 1).factorial : ℚ) * ht
    exact_mod_cast h'
  exact (coprime_sq_two_factorial p hp).dvd_of_dvd_mul_left ⟨_, h⟩

theorem cube_dvd_prod_sub (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℤ) ^ 3 ∣ ∏ k ∈ Finset.range (p - 1), ((p : ℤ) + ((k : ℤ) + 1)) - ((p - 1).factorial : ℤ) := by
  obtain ⟨a, b, ha, h⟩ := prod_expand (p - 1)
  obtain ⟨s, hs⟩ := sq_dvd_linear_coeff p hp a ha
  obtain ⟨c, hc⟩ := h p
  obtain ⟨d, hd⟩ := h (-(p : ℤ))
  have hev : Even (p - 1) := (Fact.out : p.Prime).even_sub_one (by omega)
  have hr := prod_neg_reflect (p - 1) hev
  have e : ((p - 1 : ℕ) : ℤ) + 1 = p := by omega
  rw [e] at hr
  rw [hr] at hd
  refine ⟨2 * s + c + d, ?_⟩
  rw [hc]
  linear_combination 2 * (p : ℤ) * hs - hd

theorem prod_eq_factorial_mul_choose (p : ℕ) (hp : 1 ≤ p) :
    ∏ k ∈ Finset.range (p - 1), ((p : ℤ) + ((k : ℤ) + 1)) = ((p - 1).factorial : ℤ) * ((2 * p - 1).choose (p - 1) : ℤ) := by
  have h1 := Nat.ascFactorial_eq_factorial_mul_choose p (p - 1)
  have h2 := Nat.ascFactorial_eq_prod_range (p + 1) (p - 1)
  have e : p + (p - 1) = 2 * p - 1 := by omega
  rw [e] at h1
  have h3 := h2.symm.trans h1
  have h4 : ((∏ i ∈ Finset.range (p - 1), (p + 1 + i) : ℕ) : ℤ) = (((p - 1).factorial * (2 * p - 1).choose (p - 1) : ℕ) : ℤ) := congrArg _ h3
  push_cast at h4
  rw [← h4]
  exact Finset.prod_congr rfl (fun k _ => by push_cast; ring)

theorem wolstenholme_choose_int (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℤ) ^ 3 ∣ ((2 * p - 1).choose (p - 1) : ℤ) - 1 := by
  have h := cube_dvd_prod_sub p hp
  rw [prod_eq_factorial_mul_choose p (by omega)] at h
  have h' : (p : ℤ) ^ 3 ∣ ((p - 1).factorial : ℤ) * (((2 * p - 1).choose (p - 1) : ℤ) - 1) := by
    rw [mul_sub, mul_one]; exact h
  have hc := coprime_sq_two_factorial p hp
  have h1 : IsCoprime (p : ℤ) (2 * ((p - 1).factorial : ℤ) ^ 2) :=
    (IsCoprime.pow_left_iff (by norm_num)).mp hc
  have h2 : IsCoprime (p : ℤ) ((p - 1).factorial : ℤ) :=
    h1.of_isCoprime_of_dvd_right ⟨2 * ((p - 1).factorial : ℤ), by ring⟩
  exact (IsCoprime.pow_left h2).dvd_of_dvd_mul_left h'

theorem babbage_choose_int (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (p : ℤ) ^ 2 ∣ ((2 * p - 1).choose (p - 1) : ℤ) - 1 := by
  rcases (by omega : p = 3 ∨ p = 4 ∨ 5 ≤ p) with h | h | h
  · subst h; decide
  · subst h; exact absurd (Fact.out : Nat.Prime 4) (by norm_num)
  · exact (dvd_trans (by exact pow_dvd_pow (p : ℤ) (by norm_num : 2 ≤ 3)) (wolstenholme_choose_int p h))

theorem coeffs_dvd (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a b : ℤ)
    (ha : (a : ℚ) = ((p - 1).factorial : ℚ) * harmonic (p - 1))
    (h : ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range (p - 1), (x + ((k : ℤ) + 1))
          = ((p - 1).factorial : ℤ) + a * x + b * x ^ 2 + c * x ^ 3) :
    ∃ s t : ℤ, a = (p : ℤ) ^ 2 * s ∧ b = (p : ℤ) * t := by
  obtain ⟨s, hs⟩ := sq_dvd_linear_coeff p hp a ha
  obtain ⟨d, hd⟩ := h (-(p : ℤ))
  have hev : Even (p - 1) := (Fact.out : p.Prime).even_sub_one (by omega)
  have hr := prod_neg_reflect (p - 1) hev
  have e : ((p - 1 : ℕ) : ℤ) + 1 = p := by omega
  rw [e] at hr
  rw [hr] at hd
  refine ⟨s, s + d, hs, ?_⟩
  have hp0 : ((p : ℤ)) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hp0
  linear_combination (p : ℤ) * hs - hd

theorem prod_mp_sub (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (m : ℕ) :
    (p : ℤ) ^ 3 ∣ (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1)) - ((p - 1).factorial : ℤ) := by
  obtain ⟨a, b, ha, h⟩ := prod_expand (p - 1)
  obtain ⟨s, t, hs, ht⟩ := coeffs_dvd p hp a b ha h
  obtain ⟨c, hc⟩ := h ((m : ℤ) * p)
  have hsh : (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1)) =
      ∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + ((k : ℤ) + 1)) :=
    Finset.prod_congr rfl (fun k _ => by ring)
  rw [hsh, hc]
  exact ⟨s * m + t * m ^ 2 + c * m ^ 3, by rw [hs, ht]; ring⟩

theorem W_congr (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ) :
    (p : ℤ) ^ 3 ∣ ((∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)
      - ((p - 1).factorial : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    push_cast
    push_cast at ih
    convert dvd_mul_sub_mul ih (prod_mp_sub p hp n) using 2 <;> push_cast <;> ring_nf

theorem factorial_mul_eq (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (n * p).factorial
      = p ^ n * n.factorial * ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : (n * p + p).factorial = (n * p).factorial * ∏ i ∈ Finset.range p, (n * p + 1 + i) := by
      rw [← Nat.ascFactorial_eq_prod_range, Nat.factorial_mul_ascFactorial]
    have hsplit : ∏ i ∈ Finset.range p, (n * p + 1 + i) =
        (∏ i ∈ Finset.range (p - 1), (n * p + 1 + i)) * (n * p + p) := by
      have hp' : p = (p - 1) + 1 := by omega
      rw [hp', Finset.prod_range_succ]
      congr 1
      omega
    have hterm : ∏ i ∈ Finset.range (p - 1), (n * p + 1 + i) =
        ∏ k ∈ Finset.range (p - 1), (n * p + k + 1) :=
      Finset.prod_congr rfl (fun k _ => by omega)
    have hmul : (n + 1) * p = n * p + p := by ring
    rw [hmul, key, hsplit, hterm, ih, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    ring

theorem choose_mul_W_eq (p : ℕ) (hp : 1 ≤ p) (a b : ℕ) (hba : b ≤ a) :
    (a * p).choose (b * p)
        * ((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1))
          * ∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1))
      = a.choose b * ∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) := by
  have hab : b + (a - b) = a := by omega
  have hle : b * p ≤ a * p := Nat.mul_le_mul_right p hba
  have hsub : a * p - b * p = (a - b) * p := by rw [← Nat.sub_mul]
  have h1 := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hba
  have e1 := factorial_mul_eq p hp a
  have e2 := factorial_mul_eq p hp b
  have e3 := factorial_mul_eq p hp (a - b)
  have hp2 : p ^ a = p ^ b * p ^ (a - b) := by rw [← pow_add, hab]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ a * (b.factorial * (a - b).factorial) by positivity)
  calc p ^ a * (b.factorial * (a - b).factorial) * ((a * p).choose (b * p) * ((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)) * ∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)))
      = (a * p).choose (b * p) * (p ^ b * b.factorial * ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)) * (p ^ (a - b) * (a - b).factorial * ∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)) := by rw [hp2]; ring
    _ = (a * p).choose (b * p) * (b * p).factorial * ((a - b) * p).factorial := by rw [e2, e3]
    _ = (a * p).factorial := h1
    _ = p ^ a * a.factorial * ∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) := e1
    _ = p ^ a * (a.choose b * b.factorial * (a - b).factorial) * ∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) := by rw [h2]
    _ = p ^ a * (b.factorial * (a - b).factorial) * (a.choose b * ∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)) := by ring

theorem coprime_p_factorial (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    IsCoprime ((p : ℤ) ^ 3) (((p - 1).factorial : ℤ) ^ 3) := by
  have hc := coprime_sq_two_factorial p hp
  have h1 : IsCoprime ((p : ℤ)) (2 * ((p - 1).factorial : ℤ) ^ 2) :=
    (IsCoprime.pow_left_iff (by norm_num)).mp hc
  have h2 : IsCoprime ((p : ℤ)) (((p - 1).factorial : ℤ)) :=
    h1.of_isCoprime_of_dvd_right ⟨2 * ((p - 1).factorial : ℤ), by ring⟩
  exact (h2.pow_left).pow_right

theorem ljunggren (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a b : ℕ) (hba : b ≤ a) :
    (p : ℤ) ^ 3 ∣ (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) := by
  have hkey : (((a * p).choose (b * p) : ℕ) : ℤ) * ((((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) * (((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ))) = ((a.choose b : ℕ) : ℤ) * (((∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) (choose_mul_W_eq p (by omega) a b hba)
  have hab : b + (a - b) = a := by omega
  have hWbc : (p : ℤ) ^ 3 ∣ (((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) * (((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) - ((p - 1).factorial : ℤ) ^ a := by
    have h1 := W_congr p hp b
    have h2 := W_congr p hp (a - b)
    have h3 : (p : ℤ) ^ 3 ∣ (((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * (((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ))) - ((p - 1).factorial : ℤ) ^ b * ((p - 1).factorial : ℤ) ^ (a - b) := by
      exact dvd_mul_sub_mul h1 h2
    have h4 : ((p - 1).factorial : ℤ) ^ b * ((p - 1).factorial : ℤ) ^ (a - b) = ((p - 1).factorial : ℤ) ^ a := by
      rw [← pow_add, hab]
    rwa [h4] at h3
  have hmain : (p : ℤ) ^ 3 ∣ ((((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ)) * ((p - 1).factorial : ℤ) ^ a := by
    have d1 := Dvd.dvd.mul_left hWbc ((((a * p).choose (b * p) : ℕ) : ℤ))
    have d2 := Dvd.dvd.mul_left (W_congr p hp a) (((a.choose b : ℕ) : ℤ))
    have h5 := dvd_sub d2 d1
    rw [mul_sub, mul_sub, hkey] at h5
    convert h5 using 1
    ring
  have h2 : IsCoprime ((p : ℤ) ^ 3) (((p - 1).factorial : ℤ)) := by
    have h3 := coprime_p_factorial p hp
    have h4 : IsCoprime ((p : ℤ) ^ 3) (((p - 1).factorial : ℤ) ^ 3) := h3
    exact (IsCoprime.pow_right_iff (by norm_num : 0 < 3)).mp h4
  exact h2.pow_right.dvd_of_dvd_mul_right hmain

theorem glaisher_choose (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a : ℕ) (ha : 1 ≤ a) :
    (p : ℤ) ^ 3 ∣ (((a * p).choose p : ℕ) : ℤ) - (a : ℤ) := by
  have h := ljunggren p hp a 1 ha
  simpa [Nat.choose_one_right] using h

theorem central_binom_cube (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℤ) ^ 3 ∣ (((2 * p).choose p : ℕ) : ℤ) - 2 := by
  have h := glaisher_choose p hp 2 (by norm_num)
  simpa using h

theorem prod_expand4 (n : ℕ) :
    ∃ A B U : ℤ, (A : ℚ) = (n.factorial : ℚ) * harmonic n ∧
      ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range n, (x + ((k : ℤ) + 1))
        = (n.factorial : ℤ) + A * x + B * x ^ 2 + U * x ^ 3 + c * x ^ 4 := by
  induction n with
  | zero => exact ⟨0, 0, 0, by simp, fun x => ⟨0, by simp⟩⟩
  | succ n ih =>
    obtain ⟨A, B, U, hA, h⟩ := ih
    refine ⟨(n.factorial : ℤ) + (n + 1) * A, A + (n + 1) * B, B + (n + 1) * U, ?_, ?_⟩
    · push_cast
      rw [hA, harmonic_succ, Nat.factorial_succ]
      push_cast
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · intro x
      obtain ⟨c, hc⟩ := h x
      refine ⟨U + (n + 1) * c + x * c, ?_⟩
      rw [Finset.prod_range_succ, hc, Nat.factorial_succ]
      push_cast
      ring

theorem prod_mp_sub4 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ s t U : ℤ, ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3)) := by
  obtain ⟨A, B, U, hA, h⟩ := prod_expand4 (p - 1)
  have h3 : ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range (p - 1), (x + ((k : ℤ) + 1)) =
      ((p - 1).factorial : ℤ) + A * x + B * x ^ 2 + c * x ^ 3 := by
    intro x
    obtain ⟨c, hc⟩ := h x
    refine ⟨U + c * x, ?_⟩
    rw [hc]
    ring
  obtain ⟨s, t', hs, ht⟩ := coeffs_dvd p hp A B hA h3
  refine ⟨s, t', U, fun m => ?_⟩
  obtain ⟨c, hc⟩ := h ((m : ℤ) * p)
  have hsh : (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
      = ∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + ((k : ℤ) + 1)) :=
    Finset.prod_congr rfl (fun k _ => by ring)
  rw [hsh, hc, hs, ht]
  exact ⟨c * m ^ 4, by ring⟩

theorem W_congr4 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t U : ℤ)
    (hkey : ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3))) (n : ℕ) :
    (p : ℤ) ^ 4 ∣ ((∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)
        * ((p - 1).factorial : ℤ)
      - (((p - 1).factorial : ℤ) ^ (n + 1)
        + (p : ℤ) ^ 3 * ((p - 1).factorial : ℤ) ^ n * ∑ j ∈ Finset.range n, (s * j + t * j ^ 2 + U * j ^ 3)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    obtain ⟨d, hd⟩ := hkey n
    obtain ⟨e, he⟩ := ih
    simp only [Finset.prod_range_succ, Finset.sum_range_succ] at *
    push_cast at *
    set X := (∏ k ∈ Finset.range (p - 1), ((n : ℤ) * p + (k : ℤ) + 1)) with hX_def
    set Pf := ((p - 1).factorial : ℤ) with hPf_def
    set f := s * (n : ℤ) + t * (n : ℤ) ^ 2 + U * (n : ℤ) ^ 3 with hf_def
    set S := ∑ j ∈ Finset.range n, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3) with hS_def
    refine ⟨e * X + (Pf ^ (n + 1) + (p : ℤ) ^ 3 * Pf ^ n * S) * d + (p : ℤ) ^ 2 * Pf ^ n * S * f, ?_⟩
    linear_combination X * he + (Pf ^ (n + 1) + (p : ℤ) ^ 3 * Pf ^ n * S) * hd

theorem p4_algebra (q Pf Pa Pb Pc Gb Gc Ga Cp Cab Xb Xc Xa : ℤ)
    (hpow : Pa = Pb * Pc)
    (h1 : q ^ 4 ∣ Xb * Pf - Pb * (Pf + q ^ 3 * Gb))
    (h2 : q ^ 4 ∣ Xc * Pf - Pc * (Pf + q ^ 3 * Gc))
    (h3 : q ^ 4 ∣ Xa * Pf - Pa * (Pf + q ^ 3 * Ga))
    (hex : Cp * (Xb * Xc) = Cab * Xa) :
    q ^ 4 ∣ (Cp * (Pf + q ^ 3 * (Gb + Gc)) - Cab * (Pf + q ^ 3 * Ga)) * (Pa * Pf) := by
  have k1 : q ^ 4 ∣ Cp * ((Xb * Pf) * (Xc * Pf))
      - Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc))) := by
    have h := dvd_mul_sub_mul h1 h2
    have e : (Xb * Pf) * (Xc * Pf) - (Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc))
        = (Xb * Pf) * (Xc * Pf) - (Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)) := rfl
    have := h.mul_left Cp
    have e2 : Cp * ((Xb * Pf) * (Xc * Pf) - (Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
        = Cp * ((Xb * Pf) * (Xc * Pf)) - Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc))) := by
      ring
    rwa [e2] at this
  have k2 : q ^ 4 ∣ Cab * ((Xa * Pf) * Pf) - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf) := by
    have h := (h3.mul_right Pf).mul_left Cab
    have e : Cab * ((Xa * Pf - Pa * (Pf + q ^ 3 * Ga)) * Pf)
        = Cab * ((Xa * Pf) * Pf) - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf) := by ring
    rwa [e] at h
  have hzero : Cp * ((Xb * Pf) * (Xc * Pf)) - Cab * ((Xa * Pf) * Pf) = 0 := by
    linear_combination Pf ^ 2 * hex
  have k3 : q ^ 4 ∣ Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
      - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf) := by
    have h := dvd_sub k1 k2
    have e : Cp * ((Xb * Pf) * (Xc * Pf)) - Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
        - (Cab * ((Xa * Pf) * Pf) - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf))
        = -(Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
            - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf)) := by linear_combination hzero
    rw [e] at h
    exact (dvd_neg).mp h
  have e2 : (Cp * (Pf + q ^ 3 * (Gb + Gc)) - Cab * (Pf + q ^ 3 * Ga)) * (Pa * Pf)
      = (Cp * ((Pb * (Pf + q ^ 3 * Gb)) * (Pc * (Pf + q ^ 3 * Gc)))
        - Cab * ((Pa * (Pf + q ^ 3 * Ga)) * Pf)) - q ^ 4 * (q ^ 2 * Cp * Pa * Gb * Gc) := by
    first
      | linear_combination (-(Cp * (Pf + q ^ 3 * Gb) * (Pf + q ^ 3 * Gc))) * hpow
      | linear_combination (Cp * (Pf + q ^ 3 * Gb) * (Pf + q ^ 3 * Gc)) * hpow
  rw [e2]
  exact dvd_sub k3 ⟨q ^ 2 * Cp * Pa * Gb * Gc, rfl⟩

theorem ljunggren_p4_mul (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t U : ℤ)
    (hkey : ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3))) (a b : ℕ) (hba : b ≤ a) :
    (p : ℤ) ^ 4 ∣ ((((a * p).choose (b * p) : ℕ) : ℤ)
        * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * ((∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3)) + (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))))
      - ((a.choose b : ℕ) : ℤ) * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3))))
      * ((p - 1).factorial : ℤ) ^ (a + 1) := by
  have hab : b + (a - b) = a := by omega
  have hpow : ((p - 1).factorial : ℤ) ^ a = ((p - 1).factorial : ℤ) ^ b * ((p - 1).factorial : ℤ) ^ (a - b) := by
    rw [← pow_add, hab]
  have hx1 : (p : ℤ) ^ 4 ∣ ((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * ((p - 1).factorial : ℤ) - ((p - 1).factorial : ℤ) ^ b * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3))) := by
    have h := W_congr4 p hp s t U hkey b
    convert h using 1; ring
  have hx2 : (p : ℤ) ^ 4 ∣ ((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * ((p - 1).factorial : ℤ) - ((p - 1).factorial : ℤ) ^ (a - b) * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))) := by
    have h := W_congr4 p hp s t U hkey (a - b)
    convert h using 1; ring
  have hx3 : (p : ℤ) ^ 4 ∣ ((∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * ((p - 1).factorial : ℤ) - ((p - 1).factorial : ℤ) ^ a * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3))) := by
    have h := W_congr4 p hp s t U hkey a
    convert h using 1; ring
  have hex : (((a * p).choose (b * p) : ℕ) : ℤ) * (((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * ((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) = ((a.choose b : ℕ) : ℤ) * ((∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) (choose_mul_W_eq p (by omega) a b hba)
  have key := p4_algebra (p : ℤ) ((p - 1).factorial : ℤ) (((p - 1).factorial : ℤ) ^ a) (((p - 1).factorial : ℤ) ^ b) (((p - 1).factorial : ℤ) ^ (a - b)) (∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3)) (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3)) (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3)) (((a * p).choose (b * p) : ℕ) : ℤ) ((a.choose b : ℕ) : ℤ) ((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) ((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) ((∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) hpow hx1 hx2 hx3 hex
  convert key using 2; ring

theorem ljunggren_p4 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ s t U : ℤ, ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
          * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * ((∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3)) + (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))))
        - ((a.choose b : ℕ) : ℤ) * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3))) := by
  obtain ⟨s, t, U, hkey⟩ := prod_mp_sub4 p hp
  refine ⟨s, t, U, fun a b hba => ?_⟩
  have hmul := ljunggren_p4_mul p hp s t U hkey a b hba
  have h2 : IsCoprime ((p : ℤ) ^ 4) (((p - 1).factorial : ℤ)) := by
    have h := coprime_p_factorial p hp
    have h1 : IsCoprime ((p : ℤ)) (((p - 1).factorial : ℤ)) :=
      (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
    exact h1.pow_left
  exact (h2.pow_right).dvd_of_dvd_mul_right hmul

theorem prod_reflect_shift (n : ℕ) (hn : Even n) (x : ℤ) :
    ∏ k ∈ Finset.range n, (-((n : ℤ) + 1) - x + ((k : ℤ) + 1))
      = ∏ k ∈ Finset.range n, (x + ((k : ℤ) + 1)) := by
  rw [← Finset.prod_range_reflect]
  have h1 : ∏ j ∈ Finset.range n, (-((n : ℤ) + 1) - x + (((n - 1 - j : ℕ) : ℤ) + 1))
      = ∏ j ∈ Finset.range n, (-1 : ℤ) * (x + ((j : ℤ) + 1)) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have e : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by omega
    rw [e]; ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hn.neg_one_pow, one_mul]

theorem refl_rel0 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (A B U : ℤ)
    (h : ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range (p - 1), (x + ((k : ℤ) + 1))
          = ((p - 1).factorial : ℤ) + A * x + B * x ^ 2 + U * x ^ 3 + c * x ^ 4) :
    ∃ c : ℤ, A - B * (p : ℤ) + U * (p : ℤ) ^ 2 = c * (p : ℤ) ^ 3 := by
  obtain ⟨d, hd⟩ := h (-(p : ℤ))
  have hev : Even (p - 1) := (Fact.out : p.Prime).even_sub_one (by omega)
  have hr := prod_neg_reflect (p - 1) hev
  have e : ((p - 1 : ℕ) : ℤ) + 1 = p := by omega
  rw [e] at hr
  rw [hr] at hd
  refine ⟨d, ?_⟩
  have hp0 : ((p : ℤ)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp0
  linear_combination hd

theorem refl_rel1 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (A B U : ℤ)
    (h : ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range (p - 1), (x + ((k : ℤ) + 1))
          = ((p - 1).factorial : ℤ) + A * x + B * x ^ 2 + U * x ^ 3 + c * x ^ 4) :
    ∃ c : ℤ, 3 * A - 3 * B * (p : ℤ) + 9 * U * (p : ℤ) ^ 2 = c * (p : ℤ) ^ 3 := by
  obtain ⟨c1, h1⟩ := h (p : ℤ)
  obtain ⟨c2, h2⟩ := h (-(2 * (p : ℤ)))
  have hev : Even (p - 1) := (Fact.out : p.Prime).even_sub_one (by omega)
  have hr := prod_reflect_shift (p - 1) hev (p : ℤ)
  have e : ((p - 1 : ℕ) : ℤ) + 1 = p := by omega
  rw [e] at hr
  have hsh : ∏ k ∈ Finset.range (p - 1), (-(p : ℤ) - (p : ℤ) + ((k : ℤ) + 1))
      = ∏ k ∈ Finset.range (p - 1), ((-(2 * (p : ℤ))) + ((k : ℤ) + 1)) :=
    Finset.prod_congr rfl (fun k _ => by ring)
  rw [hsh, h2, h1] at hr
  refine ⟨16 * c2 - c1, ?_⟩
  have hp0 : ((p : ℤ)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp0
  linear_combination -hr

theorem u_dvd (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (A B U : ℤ)
    (h0 : ∃ c : ℤ, A - B * (p : ℤ) + U * (p : ℤ) ^ 2 = c * (p : ℤ) ^ 3)
    (h1 : ∃ c : ℤ, 3 * A - 3 * B * (p : ℤ) + 9 * U * (p : ℤ) ^ 2 = c * (p : ℤ) ^ 3) :
    (p : ℤ) ∣ U := by
  obtain ⟨c0, hc0⟩ := h0
  obtain ⟨c1, hc1⟩ := h1
  have hp2 : ((p : ℤ)) ^ 2 ≠ 0 := by positivity
  have h6 : 6 * U = (p : ℤ) * (c1 - 3 * c0) := by
    apply mul_left_cancel₀ hp2
    linear_combination hc1 - 3 * hc0
  have hdvd : (p : ℤ) ∣ 6 * U := ⟨c1 - 3 * c0, h6⟩
  have hpp : Prime ((p : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by exact_mod_cast Fact.out)
  have h2 : ¬(p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have hp' : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  have h3 : ¬(p : ℤ) ∣ 3 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have hp' : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  have h6' : (p : ℤ) ∣ 2 * (3 * U) := by
    have : (2 : ℤ) * (3 * U) = 6 * U := by ring
    rw [this]; exact hdvd
  rcases hpp.dvd_mul.mp h6' with h2d | h3U
  · exact absurd h2d h2
  · rcases hpp.dvd_mul.mp h3U with h3d | hU
    · exact absurd h3d h3
    · exact hU

theorem ab_dvd (p : ℕ) (A B U : ℤ) (hU : (p : ℤ) ∣ U)
    (h0 : ∃ c : ℤ, A - B * (p : ℤ) + U * (p : ℤ) ^ 2 = c * (p : ℤ) ^ 3) :
    (p : ℤ) ^ 3 ∣ A - B * (p : ℤ) := by
  obtain ⟨c, hc⟩ := h0
  obtain ⟨u, hu⟩ := hU
  use c - u
  have h1 : (U : ℤ) = (p : ℤ) * u := hu
  have h2 : (U : ℤ) * (p : ℤ) ^ 2 = (p : ℤ) ^ 3 * u := by
    rw [h1]; ring
  linarith

theorem st_dvd (p : ℕ) (hp : 5 ≤ p) (A B s t : ℤ)
    (hA : A = (p : ℤ) ^ 2 * s) (hB : B = (p : ℤ) * t)
    (hab : (p : ℤ) ^ 3 ∣ A - B * (p : ℤ)) :
    (p : ℤ) ∣ s - t := by
  obtain ⟨c, hc⟩ := hab
  refine ⟨c, ?_⟩
  have hp2 : ((p : ℤ)) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hp2
  rw [hA, hB] at hc
  linear_combination hc

theorem G_closed (s t U : ℤ) (n : ℕ) :
    12 * (∑ j ∈ Finset.range n, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
      = 6 * s * ((n : ℤ) * ((n : ℤ) - 1)) + 2 * t * ((n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1))
        + 3 * U * ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    push_cast
    linear_combination ih

theorem G_diff (s t U : ℤ) (a b : ℕ) (hba : b ≤ a) :
    12 * (((∑ j ∈ Finset.range a, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range b, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range (a - b), (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3)))
        - t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))))
      = 12 * (b : ℤ) * ((a : ℤ) - (b : ℤ)) * (s - t)
        + 3 * U * (((a : ℤ) * ((a : ℤ) - 1)) ^ 2 - ((b : ℤ) * ((b : ℤ) - 1)) ^ 2
            - (((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ) - 1)) ^ 2) := by
  have ha := G_closed s t U a
  have hb := G_closed s t U b
  have hc := G_closed s t U (a - b)
  have e : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
  rw [e] at hc
  linear_combination ha - hb - hc

theorem G_diff_dvd (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t U : ℤ)
    (hU : (p : ℤ) ∣ U) (hst : (p : ℤ) ∣ s - t) (a b : ℕ) (hba : b ≤ a) :
    (p : ℤ) ∣ ((∑ j ∈ Finset.range a, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range b, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range (a - b), (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3)))
      - t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) := by
  have hid := G_diff s t U a b hba
  obtain ⟨d, hd⟩ := hst
  obtain ⟨u, hu⟩ := hU
  have hp12 : ¬ ((p : ℤ) ∣ 12) := by
    intro hc
    have hn : (p : ℕ) ∣ 12 := by exact_mod_cast hc
    have hle : p ≤ 12 := Nat.le_of_dvd (by norm_num) hn
    interval_cases p <;> simp_all (config := {decide := true})
  have h12 : (p : ℤ) ∣ 12 * ((∑ j ∈ Finset.range a, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range b, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range (a - b), (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
    rw [hid, hd, hu]
    exact ⟨12 * (b : ℤ) * ((a : ℤ) - (b : ℤ)) * d
      + 3 * u * (((a : ℤ) * ((a : ℤ) - 1)) ^ 2 - ((b : ℤ) * ((b : ℤ) - 1)) ^ 2
          - (((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ) - 1)) ^ 2), by ring⟩
  have hpp : Prime ((p : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by exact_mod_cast Fact.out)
  rcases (hpp.dvd_mul.mp h12) with hcase | hcase
  exact absurd hcase hp12
  exact hcase

theorem shape_algebra (q Pf X Y Gb Gc Ga t m : ℤ)
    (h1 : q ^ 4 ∣ X * (Pf + q ^ 3 * (Gb + Gc)) - Y * (Pf + q ^ 3 * Ga))
    (h2 : q ^ 3 ∣ X - Y)
    (h3 : q ∣ Ga - Gb - Gc - t * m) :
    q ^ 4 ∣ (X - Y) * Pf - q ^ 3 * Y * t * m := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨d, hd⟩ := h2
  obtain ⟨e, he⟩ := h3
  refine ⟨k + Y * e - q ^ 2 * d * (Gb + Gc), ?_⟩
  linear_combination hk + q ^ 3 * Y * he - q ^ 3 * (Gb + Gc) * hd

theorem clean_algebra (q Pf X Y t m : ℤ)
    (hs : q ^ 4 ∣ (X - Y) * Pf - q ^ 3 * Y * t * m)
    (hw : q ∣ Pf + 1)
    (hcop : IsCoprime (q ^ 4) Pf) :
    q ^ 4 ∣ X - Y * (1 - q ^ 3 * t * m) := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨w, hw'⟩ := hw
  have hmul : q ^ 4 ∣ (X - Y * (1 - q ^ 3 * t * m)) * Pf := by
    refine ⟨k + Y * t * m * w, ?_⟩
    linear_combination hk + q ^ 3 * Y * t * m * hw'
  exact hcop.dvd_of_dvd_mul_right hmul

theorem wilson_dvd (p : ℕ) [Fact p.Prime] :
    (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have h := ZMod.wilsons_lemma p
  simp [h]

theorem prod_mp_sub5 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ s t U : ℤ, (p : ℤ) ∣ U ∧ (p : ℤ) ∣ s - t ∧ ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3)) := by
  obtain ⟨A, B, U, hA, h⟩ := prod_expand4 (p - 1)
  have h3 : ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range (p - 1), (x + ((k : ℤ) + 1)) =
      ((p - 1).factorial : ℤ) + A * x + B * x ^ 2 + c * x ^ 3 := by
    intro x
    obtain ⟨c, hc⟩ := h x
    exact ⟨U + c * x, by rw [hc]; ring⟩
  obtain ⟨s, t', hs, ht⟩ := coeffs_dvd p hp A B hA h3
  have hU : (p : ℤ) ∣ U := u_dvd p hp A B U (refl_rel0 p hp A B U h) (refl_rel1 p hp A B U h)
  have hst : (p : ℤ) ∣ s - t' :=
    st_dvd p hp A B s t' hs ht (ab_dvd p A B U hU (refl_rel0 p hp A B U h))
  refine ⟨s, t', U, hU, hst, fun m => ?_⟩
  obtain ⟨c, hc⟩ := h ((m : ℤ) * p)
  have hsh : ∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1)
      = ∏ k ∈ Finset.range (p - 1), (((m : ℤ) * p) + ((k : ℤ) + 1)) := by
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [hsh, hc, hs, ht]
  exact ⟨c * m ^ 4, by ring⟩

theorem ljunggren_p4_param (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t U : ℤ)
    (hkey : ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3)))
    (a b : ℕ) (hba : b ≤ a) :
    (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
        * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * ((∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3)) + (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))))
      - ((a.choose b : ℕ) : ℤ) * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3))) := by
  have hmul := ljunggren_p4_mul p hp s t U hkey a b hba
  have h2 : IsCoprime ((p : ℤ) ^ 4) (((p - 1).factorial : ℤ)) := by
    have h := coprime_p_factorial p hp
    have h1 : IsCoprime ((p : ℤ)) (((p - 1).factorial : ℤ)) :=
      (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
    exact h1.pow_left
  exact (h2.pow_right).dvd_of_dvd_mul_right hmul

theorem ljunggren_p4_shape (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ t : ℤ, ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ ((((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ)) * ((p - 1).factorial : ℤ)
        - (p : ℤ) ^ 3 * ((a.choose b : ℕ) : ℤ) * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) := by
  obtain ⟨s, t, U, hU, hst, hkey⟩ := prod_mp_sub5 p hp
  refine ⟨t, fun a b hba => ?_⟩
  have h1 := ljunggren_p4_param p hp s t U hkey a b hba
  have h2 := ljunggren p hp a b hba
  have h3 := G_diff_dvd p hp s t U hU hst a b hba
  exact shape_algebra (p : ℤ) ((p - 1).factorial : ℤ) (((a * p).choose (b * p) : ℕ) : ℤ)
    ((a.choose b : ℕ) : ℤ) (∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3))
    (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))
    (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3)) t
    ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) h1 h2 h3

theorem ljunggren_p4_clean (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ t : ℤ, ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
        - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
  obtain ⟨t, hsh⟩ := ljunggren_p4_shape p hp
  refine ⟨t, fun a b hba => ?_⟩
  have hcop : IsCoprime ((p : ℤ) ^ 4) (((p - 1).factorial : ℤ)) := by
    have h := coprime_p_factorial p hp
    have h1 : IsCoprime ((p : ℤ)) (((p - 1).factorial : ℤ)) :=
      (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
    exact h1.pow_left
  have h1 := clean_algebra (p : ℤ) ((p - 1).factorial : ℤ)
    (((a * p).choose (b * p) : ℕ) : ℤ) ((a.choose b : ℕ) : ℤ) t
    ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))
    (hsh a b hba) (wilson_dvd p) hcop
  have h2 : (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
    have h3 : (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))))
        = (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) + (p : ℤ) ^ 3 * ((a.choose b : ℕ) : ℤ) * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) := by ring
    rw [h3]
    have h4 : (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) + (p : ℤ) ^ 3 * ((a.choose b : ℕ) : ℤ) * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) := by
      have h5 : (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) + (p : ℤ) ^ 3 * ((a.choose b : ℕ) : ℤ) * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))
          = (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by ring
      rw [h5]
      exact h1
    exact h4
  exact h2

theorem prod_expand_quad (n : ℕ) :
    ∃ A B U : ℤ, (A : ℚ) = (n.factorial : ℚ) * harmonic n ∧
      ((n.factorial : ℚ)) ^ 2 * (∑ k ∈ Finset.range n, (1 : ℚ) / ((k : ℚ) + 1) ^ 2)
        = (A : ℚ) ^ 2 - 2 * (B : ℚ) * (n.factorial : ℚ) ∧
      ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range n, (x + ((k : ℤ) + 1))
        = (n.factorial : ℤ) + A * x + B * x ^ 2 + U * x ^ 3 + c * x ^ 4 := by
  induction n with
  | zero => exact ⟨0, 0, 0, by simp, by simp, fun x => ⟨0, by simp⟩⟩
  | succ n ih =>
    obtain ⟨A, B, U, hA, hQ, h⟩ := ih
    refine ⟨(n.factorial : ℤ) + (n + 1) * A, A + (n + 1) * B, B + (n + 1) * U, ?_, ?_, ?_⟩
    · push_cast
      rw [hA, harmonic_succ, Nat.factorial_succ]
      push_cast
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · rw [Finset.sum_range_succ, Nat.factorial_succ]
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      linear_combination ((n : ℚ) + 1) ^ 2 * hQ
    · intro x
      obtain ⟨c, hc⟩ := h x
      refine ⟨U + (n + 1) * c + x * c, ?_⟩
      rw [Finset.prod_range_succ, hc, Nat.factorial_succ]
      push_cast
      ring

theorem prod_mp_sub6 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ s t U : ℤ, (p : ℤ) ∣ U ∧ (p : ℤ) ∣ s - t ∧
      (∀ m : ℕ, (p : ℤ) ^ 4 ∣
        (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
          - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3))) ∧
      (∀ Qv : ℤ, (Qv : ℚ) = (((p - 1).factorial : ℚ)) ^ 2
            * (∑ k ∈ Finset.range (p - 1), (1 : ℚ) / ((k : ℚ) + 1) ^ 2) →
        Qv = (p : ℤ) ^ 4 * s ^ 2 - 2 * (p : ℤ) * t * ((p - 1).factorial : ℤ)) := by
  obtain ⟨A, B, U, hA, hQ, h⟩ := prod_expand_quad (p - 1)
  have h3 : ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range (p - 1), (x + ((k : ℤ) + 1)) =
      ((p - 1).factorial : ℤ) + A * x + B * x ^ 2 + c * x ^ 3 := by
    intro x
    obtain ⟨c, hc⟩ := h x
    exact ⟨U + c * x, by rw [hc]; ring⟩
  obtain ⟨s, t', hs, ht⟩ := coeffs_dvd p hp A B hA h3
  have hU : (p : ℤ) ∣ U := u_dvd p hp A B U (refl_rel0 p hp A B U h) (refl_rel1 p hp A B U h)
  have hst : (p : ℤ) ∣ s - t' :=
    st_dvd p hp A B s t' hs ht (ab_dvd p A B U hU (refl_rel0 p hp A B U h))
  refine ⟨s, t', U, hU, hst, fun m => ?_, fun Qv hQv => ?_⟩
  · obtain ⟨c, hc⟩ := h ((m : ℤ) * p)
    have hsh : ∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1)
        = ∏ k ∈ Finset.range (p - 1), (((m : ℤ) * p) + ((k : ℤ) + 1)) := by
      apply Finset.prod_congr rfl
      intro k _
      ring
    rw [hsh, hc, hs, ht]
    exact ⟨c * m ^ 4, by ring⟩
  · have hAq : (A : ℚ) = (p : ℚ) ^ 2 * (s : ℚ) := by exact_mod_cast hs
    have hBq : (B : ℚ) = (p : ℚ) * (t' : ℚ) := by exact_mod_cast ht
    have hcast : (Qv : ℚ) = (p : ℚ) ^ 4 * (s : ℚ) ^ 2
        - 2 * (p : ℚ) * (t' : ℚ) * (((p - 1).factorial : ℚ)) := by
      rw [hQv, hQ, hAq, hBq]
      ring
    exact_mod_cast hcast

theorem bern_step (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t Qv beta delta : ℤ)
    (hQ : Qv = (p : ℤ) ^ 4 * s ^ 2 - 2 * (p : ℤ) * t * ((p - 1).factorial : ℤ))
    (hw : (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1)
    (hG : (p : ℤ) ^ 2 ∣ 3 * delta * Qv
        - 2 * (p : ℤ) * beta * ((p - 1).factorial : ℤ) ^ 2) :
    (p : ℤ) ∣ 3 * delta * t - beta := by
  obtain ⟨k, hk⟩ := hG
  obtain ⟨w, hw'⟩ := hw
  rw [hQ] at hk
  have hp0 : ((p : ℤ)) ≠ 0 := by positivity
  have hkey : 2 * ((p - 1).factorial : ℤ) * (3 * delta * t + beta * ((p - 1).factorial : ℤ))
      = (p : ℤ) * (3 * delta * (p : ℤ) ^ 2 * s ^ 2 - k) := by
    apply mul_left_cancel₀ hp0
    linear_combination -hk
  have hpp : Prime ((p : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by exact_mod_cast Fact.out)
  have hdvd : (p : ℤ) ∣ 2 * ((p - 1).factorial : ℤ)
      * (3 * delta * t + beta * ((p - 1).factorial : ℤ)) :=
    ⟨3 * delta * (p : ℤ) ^ 2 * s ^ 2 - k, hkey⟩
  have h2 : ¬ ((p : ℤ) ∣ 2) := by
    intro hc
    have := Int.le_of_dvd (by norm_num) hc
    omega
  have hP : ¬ ((p : ℤ) ∣ ((p - 1).factorial : ℤ)) := by
    intro hc
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub ⟨w, hw'⟩ hc
      simpa using this
    have := Int.le_of_dvd (by norm_num) h1
    omega
  rcases hpp.dvd_mul.mp hdvd with h | h
  · rcases hpp.dvd_mul.mp h with h' | h'
    · exact absurd h' h2
    · exact absurd h' hP
  · obtain ⟨c, hc⟩ := h
    exact ⟨c - beta * w, by linear_combination hc - beta * hw'⟩

theorem ljunggren_p4_clean_param (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t U : ℤ)
    (hU : (p : ℤ) ∣ U) (hst : (p : ℤ) ∣ s - t)
    (hkey : ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3)))
    (a b : ℕ) (hba : b ≤ a) :
    (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
      - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
  have h1 := ljunggren_p4_param p hp s t U hkey a b hba
  have h2 := ljunggren p hp a b hba
  have h3 := G_diff_dvd p hp s t U hU hst a b hba
  have hsh := shape_algebra (p : ℤ) ((p - 1).factorial : ℤ) ((((a * p).choose (b * p) : ℕ) : ℤ))
    ((a.choose b : ℕ) : ℤ) (∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3))
    (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))
    (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3)) t
    ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) h1 h2 h3
  have hcop : IsCoprime ((p : ℤ) ^ 4) (((p - 1).factorial : ℤ)) := by
    have h := coprime_p_factorial p hp
    have h1' : IsCoprime ((p : ℤ)) (((p - 1).factorial : ℤ)) :=
      (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
    exact h1'.pow_left
  exact clean_algebra (p : ℤ) ((p - 1).factorial : ℤ) ((((a * p).choose (b * p) : ℕ) : ℤ))
    ((a.choose b : ℕ) : ℤ) t ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) hsh (wilson_dvd p) hcop

theorem ljunggren_p4_bernoulli (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (Qv beta delta : ℤ)
    (hQdef : (Qv : ℚ) = (((p - 1).factorial : ℚ)) ^ 2
      * (∑ k ∈ Finset.range (p - 1), (1 : ℚ) / ((k : ℚ) + 1) ^ 2))
    (hG : (p : ℤ) ^ 2 ∣ 3 * delta * Qv
      - 2 * (p : ℤ) * beta * ((p - 1).factorial : ℤ) ^ 2) :
    ∃ t : ℤ, ((p : ℤ) ∣ 3 * delta * t - beta) ∧ ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
        - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
  obtain ⟨s, t, U, hU, hst, hkey, hQid⟩ := prod_mp_sub6 p hp
  refine ⟨t, ?_, fun a b hba => ljunggren_p4_clean_param p hp s t U hU hst hkey a b hba⟩
  exact bern_step p hp s t Qv beta delta (hQid Qv hQdef) (wilson_dvd p) hG

theorem ljunggren_p4_witness_unique (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (t t' : ℤ)
    (ht : ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
        - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))))
    (ht' : ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
        - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t' * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))))) :
    (p : ℤ) ∣ t - t' := by
  obtain ⟨u, hu⟩ := ht 2 1 (by norm_num)
  obtain ⟨v, hv⟩ := ht' 2 1 (by norm_num)
  have hc : ((Nat.choose 2 1 : ℕ) : ℤ) = 2 := by norm_num
  rw [hc] at hu hv
  have hp3 : ((p : ℤ)) ^ 3 ≠ 0 := by
    have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hp
    positivity
  have hd : ((p : ℤ)) ^ 3 * ((p : ℤ)) ∣ ((p : ℤ)) ^ 3 * (4 * (t - t')) :=
    ⟨u - v, by linear_combination hu - hv⟩
  have hdvd : ((p : ℤ)) ∣ 4 * (t - t') := (mul_dvd_mul_iff_left hp3).mp hd
  have hpp : Prime ((p : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by exact_mod_cast Fact.out)
  have h4 : ¬ (((p : ℤ)) ∣ 4) := by
    intro h
    have h1 := Int.le_of_dvd (by norm_num) h
    have h2 : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    omega
  rcases hpp.dvd_mul.mp hdvd with h | h
  · exact absurd h h4
  · exact h

/-- Existence together with uniqueness modulo `p`: a single integer controls every pair,
and any other such integer agrees with it modulo `p`.  Since the witness enters the
congruence only as `t * p ^ 3` modulo `p ^ 4`, this determines all of it that the
statement can express. -/
theorem ljunggren_p4_tau_unique (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ t : ℤ, (∀ a b : ℕ, b ≤ a →
        (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
          - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))))
      ∧ ∀ t' : ℤ, (∀ a b : ℕ, b ≤ a →
        (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
          - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t' * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))))) →
        (p : ℤ) ∣ t - t' := by
  obtain ⟨t, hsh⟩ := ljunggren_p4_clean p hp
  exact ⟨t, hsh, fun t' h => ljunggren_p4_witness_unique p hp t t' hsh h⟩

#print axioms sum_range_cast_zmod
#print axioms sum_inv_sq_Ico
#print axioms sum_inv_mul_inv_sub_Ico
#print axioms cast_factorial_div
#print axioms dvd_pair_sum
#print axioms harmonic_eq_sum_Ico
#print axioms sum_inv_reflect
#print axioms two_mul_harmonic
#print axioms factorial_sq_mul_harmonic
#print axioms dvd_num_of_mul_eq
#print axioms coprime_sq_two_factorial
#print axioms harmonic_key
#print axioms wolstenholme_harmonic
#print axioms prod_expand
#print axioms prod_neg_reflect
#print axioms sq_dvd_linear_coeff
#print axioms cube_dvd_prod_sub
#print axioms prod_eq_factorial_mul_choose
#print axioms wolstenholme_choose_int
#print axioms babbage_choose_int
#print axioms coeffs_dvd
#print axioms prod_mp_sub
#print axioms W_congr
#print axioms factorial_mul_eq
#print axioms choose_mul_W_eq
#print axioms coprime_p_factorial
#print axioms ljunggren
#print axioms glaisher_choose
#print axioms central_binom_cube
#print axioms prod_expand4
#print axioms prod_mp_sub4
#print axioms W_congr4
#print axioms p4_algebra
#print axioms ljunggren_p4_mul
#print axioms ljunggren_p4
#print axioms prod_reflect_shift
#print axioms refl_rel0
#print axioms refl_rel1
#print axioms u_dvd
#print axioms ab_dvd
#print axioms st_dvd
#print axioms G_closed
#print axioms G_diff
#print axioms G_diff_dvd
#print axioms shape_algebra
#print axioms clean_algebra
#print axioms wilson_dvd
#print axioms prod_mp_sub5
#print axioms ljunggren_p4_param
#print axioms ljunggren_p4_shape
#print axioms ljunggren_p4_clean
#print axioms prod_expand_quad
#print axioms prod_mp_sub6
#print axioms bern_step
#print axioms ljunggren_p4_clean_param
#print axioms ljunggren_p4_bernoulli
#print axioms ljunggren_p4_witness_unique
#print axioms ljunggren_p4_tau_unique
