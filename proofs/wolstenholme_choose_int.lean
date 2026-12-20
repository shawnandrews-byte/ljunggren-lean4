theorem wolstenholme_choose_int (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℤ) ^ 3 ∣ ((2 * p - 1).choose (p - 1) : ℤ) - 1 := by
  have h := cube_dvd_prod_sub p hp
  rw [prod_eq_factorial_mul_choose p (by omega)] at h
  have h' : (p : ℤ) ^ 3 ∣ ((p - 1).factorial : ℤ) * (((2 * p - 1).choose (p - 1) : ℤ) - 1) := by
    rw [mul_sub, mul_one]; exact h
  have hc := coprime_sq_two_factorial p hp
  have h1 : IsCoprime (p : ℤ) (2 * ((p - 1).factorial : ℤ) ^ 2) :=
    (IsCoprime.pow_left_iff (by norm_num)).mp hc
  have h2 : IsCoprime (p : ℤ) ((p - 1).factorial : ℤ) :=
    h1.of_isCoprime_of_dvd_right ⟨2 * ((p - 1).factorial : ℤ), by ring⟩
  exact (IsCoprime.pow_left h2).dvd_of_dvd_mul_left h'
