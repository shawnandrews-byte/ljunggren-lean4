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
