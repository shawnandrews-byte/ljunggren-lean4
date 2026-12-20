theorem clean_algebra (q Pf X Y t m : ℤ)
    (hs : q ^ 4 ∣ (X - Y) * Pf - q ^ 3 * Y * t * m)
    (hw : q ∣ Pf + 1)
    (hcop : IsCoprime (q ^ 4) Pf) :
    q ^ 4 ∣ X - Y * (1 - q ^ 3 * t * m) := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨w, hw'⟩ := hw
  have hmul : q ^ 4 ∣ (X - Y * (1 - q ^ 3 * t * m)) * Pf := by
    refine ⟨k + Y * t * m * w, ?_⟩
    linear_combination hk + q ^ 3 * Y * t * m * hw'
  exact hcop.dvd_of_dvd_mul_right hmul
