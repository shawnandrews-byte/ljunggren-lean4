theorem W_congr (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ) :
    (p : ℤ) ^ 3 ∣ ((∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)
      - ((p - 1).factorial : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    push_cast
    push_cast at ih
    convert dvd_mul_sub_mul ih (prod_mp_sub p hp n) using 2 <;> push_cast <;> ring_nf
