theorem prod_expand (n : ℕ) :
    ∃ a b : ℤ, (a : ℚ) = (n.factorial : ℚ) * harmonic n ∧
      ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range n, (x + ((k : ℤ) + 1)) = (n.factorial : ℤ) + a * x + b * x ^ 2 + c * x ^ 3 := by
  induction n with
  | zero => exact ⟨0, 0, by simp, fun x => ⟨0, by simp⟩⟩
  | succ n ih =>
    obtain ⟨a, b, ha, h⟩ := ih
    refine ⟨(n.factorial : ℤ) + (n + 1) * a, a + (n + 1) * b, ?_, ?_⟩
    · push_cast
      rw [ha, harmonic_succ, Nat.factorial_succ]
      push_cast
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · intro x
      obtain ⟨c, hc⟩ := h x
      refine ⟨b + (n + 1) * c + x * c, ?_⟩
      rw [Finset.prod_range_succ, hc, Nat.factorial_succ]
      push_cast
      ring
