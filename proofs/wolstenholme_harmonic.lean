theorem wolstenholme_harmonic (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℤ) ^ 2 ∣ (harmonic (p - 1)).num := by
  obtain ⟨t, ht⟩ := harmonic_key p hp
  exact dvd_num_of_mul_eq _ _ _ t ht (coprime_sq_two_factorial p hp)
