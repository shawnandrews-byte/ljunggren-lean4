theorem prod_neg_reflect (n : ℕ) (hn : Even n) :
    ∏ k ∈ Finset.range n, (-((n : ℤ) + 1) + ((k : ℤ) + 1)) = (n.factorial : ℤ) := by
  rw [← Finset.prod_range_reflect]
  have h1 : ∏ j ∈ Finset.range n, (-((n : ℤ) + 1) + (((n - 1 - j : ℕ) : ℤ) + 1)) =
      ∏ j ∈ Finset.range n, (-1 : ℤ) * ((j : ℤ) + 1) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have e : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by omega
    rw [e]
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hn.neg_one_pow, one_mul]
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rfl
