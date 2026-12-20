theorem prod_eq_factorial_mul_choose (p : ℕ) (hp : 1 ≤ p) :
    ∏ k ∈ Finset.range (p - 1), ((p : ℤ) + ((k : ℤ) + 1)) = ((p - 1).factorial : ℤ) * ((2 * p - 1).choose (p - 1) : ℤ) := by
  have h1 := Nat.ascFactorial_eq_factorial_mul_choose p (p - 1)
  have h2 := Nat.ascFactorial_eq_prod_range (p + 1) (p - 1)
  have e : p + (p - 1) = 2 * p - 1 := by omega
  rw [e] at h1
  have h3 := h2.symm.trans h1
  have h4 : ((∏ i ∈ Finset.range (p - 1), (p + 1 + i) : ℕ) : ℤ) = (((p - 1).factorial * (2 * p - 1).choose (p - 1) : ℕ) : ℤ) := congrArg _ h3
  push_cast at h4
  rw [← h4]
  exact Finset.prod_congr rfl (fun k _ => by push_cast; ring)
