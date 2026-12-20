theorem prod_expand4 (n : ℕ) :
    ∃ A B U : ℤ, (A : ℚ) = (n.factorial : ℚ) * harmonic n ∧
      ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range n, (x + ((k : ℤ) + 1))
        = (n.factorial : ℤ) + A * x + B * x ^ 2 + U * x ^ 3 + c * x ^ 4 := by
  induction n with
  | zero => exact ⟨0, 0, 0, by simp, fun x => ⟨0, by simp⟩⟩
  | succ n ih =>
    obtain ⟨A, B, U, hA, h⟩ := ih
    refine ⟨(n.factorial : ℤ) + (n + 1) * A, A + (n + 1) * B, B + (n + 1) * U, ?_, ?_⟩
    · push_cast
      rw [hA, harmonic_succ, Nat.factorial_succ]
      push_cast
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · intro x
      obtain ⟨c, hc⟩ := h x
      refine ⟨U + (n + 1) * c + x * c, ?_⟩
      rw [Finset.prod_range_succ, hc, Nat.factorial_succ]
      push_cast
      ring
