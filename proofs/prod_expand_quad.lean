theorem prod_expand_quad (n : ℕ) :
    ∃ A B U : ℤ, (A : ℚ) = (n.factorial : ℚ) * harmonic n ∧
      ((n.factorial : ℚ)) ^ 2 * (∑ k ∈ Finset.range n, (1 : ℚ) / ((k : ℚ) + 1) ^ 2)
        = (A : ℚ) ^ 2 - 2 * (B : ℚ) * (n.factorial : ℚ) ∧
      ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range n, (x + ((k : ℤ) + 1))
        = (n.factorial : ℤ) + A * x + B * x ^ 2 + U * x ^ 3 + c * x ^ 4 := by
  induction n with
  | zero => exact ⟨0, 0, 0, by simp, by simp, fun x => ⟨0, by simp⟩⟩
  | succ n ih =>
    obtain ⟨A, B, U, hA, hQ, h⟩ := ih
    refine ⟨(n.factorial : ℤ) + (n + 1) * A, A + (n + 1) * B, B + (n + 1) * U, ?_, ?_, ?_⟩
    · push_cast
      rw [hA, harmonic_succ, Nat.factorial_succ]
      push_cast
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · rw [Finset.sum_range_succ, Nat.factorial_succ]
      have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      linear_combination ((n : ℚ) + 1) ^ 2 * hQ
    · intro x
      obtain ⟨c, hc⟩ := h x
      refine ⟨U + (n + 1) * c + x * c, ?_⟩
      rw [Finset.prod_range_succ, hc, Nat.factorial_succ]
      push_cast
      ring
