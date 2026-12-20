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
