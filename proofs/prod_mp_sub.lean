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
