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
