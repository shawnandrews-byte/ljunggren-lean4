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
