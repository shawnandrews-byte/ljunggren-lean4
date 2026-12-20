theorem glaisher_choose (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a : ℕ) (ha : 1 ≤ a) :
    (p : ℤ) ^ 3 ∣ (((a * p).choose p : ℕ) : ℤ) - (a : ℤ) := by
  have h := ljunggren p hp a 1 ha
  simpa [Nat.choose_one_right] using h
