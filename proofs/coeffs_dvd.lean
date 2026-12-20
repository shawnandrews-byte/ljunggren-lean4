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
