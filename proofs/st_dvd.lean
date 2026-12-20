theorem st_dvd (p : ℕ) (hp : 5 ≤ p) (A B s t : ℤ)
    (hA : A = (p : ℤ) ^ 2 * s) (hB : B = (p : ℤ) * t)
    (hab : (p : ℤ) ^ 3 ∣ A - B * (p : ℤ)) :
    (p : ℤ) ∣ s - t := by
  obtain ⟨c, hc⟩ := hab
  refine ⟨c, ?_⟩
  have hp2 : ((p : ℤ)) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hp2
  rw [hA, hB] at hc
  linear_combination hc
