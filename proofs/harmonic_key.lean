theorem harmonic_key (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ t : ℤ, ((2 * ((p - 1).factorial : ℤ) ^ 2 : ℤ) : ℚ) * harmonic (p - 1) = (((p : ℤ) ^ 2 : ℤ) : ℚ) * (t : ℚ) := by
  obtain ⟨t, ht⟩ := dvd_pair_sum p hp
  have h := factorial_sq_mul_harmonic p (by omega)
  rw [ht] at h
  refine ⟨(t : ℤ), ?_⟩
  push_cast at h ⊢
  rw [h]; ring
