theorem factorial_mul_eq (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (n * p).factorial
      = p ^ n * n.factorial * ∏ j ∈ Finset.range n, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : (n * p + p).factorial = (n * p).factorial * ∏ i ∈ Finset.range p, (n * p + 1 + i) := by
      rw [← Nat.ascFactorial_eq_prod_range, Nat.factorial_mul_ascFactorial]
    have hsplit : ∏ i ∈ Finset.range p, (n * p + 1 + i) =
        (∏ i ∈ Finset.range (p - 1), (n * p + 1 + i)) * (n * p + p) := by
      have hp' : p = (p - 1) + 1 := by omega
      rw [hp', Finset.prod_range_succ]
      congr 1
      omega
    have hterm : ∏ i ∈ Finset.range (p - 1), (n * p + 1 + i) =
        ∏ k ∈ Finset.range (p - 1), (n * p + k + 1) :=
      Finset.prod_congr rfl (fun k _ => by omega)
    have hmul : (n + 1) * p = n * p + p := by ring
    rw [hmul, key, hsplit, hterm, ih, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    ring
