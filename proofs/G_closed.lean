theorem G_closed (s t U : ℤ) (n : ℕ) :
    12 * (∑ j ∈ Finset.range n, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
      = 6 * s * ((n : ℤ) * ((n : ℤ) - 1)) + 2 * t * ((n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1))
        + 3 * U * ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    push_cast
    linear_combination ih
