theorem W_congr4 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t U : ℤ)
    (hkey : ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3))) (n : ℕ) :
    (p : ℤ) ^ 4 ∣ ((∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)
        * ((p - 1).factorial : ℤ)
      - (((p - 1).factorial : ℤ) ^ (n + 1)
        + (p : ℤ) ^ 3 * ((p - 1).factorial : ℤ) ^ n * ∑ j ∈ Finset.range n, (s * j + t * j ^ 2 + U * j ^ 3)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    obtain ⟨d, hd⟩ := hkey n
    obtain ⟨e, he⟩ := ih
    simp only [Finset.prod_range_succ, Finset.sum_range_succ] at *
    push_cast at *
    set X := (∏ k ∈ Finset.range (p - 1), ((n : ℤ) * p + (k : ℤ) + 1)) with hX_def
    set Pf := ((p - 1).factorial : ℤ) with hPf_def
    set f := s * (n : ℤ) + t * (n : ℤ) ^ 2 + U * (n : ℤ) ^ 3 with hf_def
    set S := ∑ j ∈ Finset.range n, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3) with hS_def
    refine ⟨e * X + (Pf ^ (n + 1) + (p : ℤ) ^ 3 * Pf ^ n * S) * d + (p : ℤ) ^ 2 * Pf ^ n * S * f, ?_⟩
    linear_combination X * he + (Pf ^ (n + 1) + (p : ℤ) ^ 3 * Pf ^ n * S) * hd
