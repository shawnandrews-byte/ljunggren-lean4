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
