theorem coprime_p_factorial (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    IsCoprime ((p : ℤ) ^ 3) (((p - 1).factorial : ℤ) ^ 3) := by
  have hc := coprime_sq_two_factorial p hp
  have h1 : IsCoprime ((p : ℤ)) (2 * ((p - 1).factorial : ℤ) ^ 2) :=
    (IsCoprime.pow_left_iff (by norm_num)).mp hc
  have h2 : IsCoprime ((p : ℤ)) (((p - 1).factorial : ℤ)) :=
    h1.of_isCoprime_of_dvd_right ⟨2 * ((p - 1).factorial : ℤ), by ring⟩
  exact (h2.pow_left).pow_right
