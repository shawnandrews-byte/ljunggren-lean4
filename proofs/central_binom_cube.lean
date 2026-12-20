theorem central_binom_cube (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℤ) ^ 3 ∣ (((2 * p).choose p : ℕ) : ℤ) - 2 := by
  have h := glaisher_choose p hp 2 (by norm_num)
  simpa using h
