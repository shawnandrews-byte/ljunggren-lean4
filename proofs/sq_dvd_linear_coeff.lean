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
