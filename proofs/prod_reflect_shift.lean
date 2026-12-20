theorem prod_reflect_shift (n : ℕ) (hn : Even n) (x : ℤ) :
    ∏ k ∈ Finset.range n, (-((n : ℤ) + 1) - x + ((k : ℤ) + 1))
      = ∏ k ∈ Finset.range n, (x + ((k : ℤ) + 1)) := by
  rw [← Finset.prod_range_reflect]
  have h1 : ∏ j ∈ Finset.range n, (-((n : ℤ) + 1) - x + (((n - 1 - j : ℕ) : ℤ) + 1))
      = ∏ j ∈ Finset.range n, (-1 : ℤ) * (x + ((j : ℤ) + 1)) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have e : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by omega
    rw [e]; ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hn.neg_one_pow, one_mul]
