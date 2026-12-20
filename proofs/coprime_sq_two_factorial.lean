theorem coprime_sq_two_factorial (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    IsCoprime ((p : ℤ) ^ 2) (2 * ((p - 1).factorial : ℤ) ^ 2) := by
  have hprime : p.Prime := Fact.out
  have h2 : Nat.Coprime p 2 :=
    (Nat.Prime.coprime_iff_not_dvd hprime).mpr (by
      intro h; have := Nat.le_of_dvd (by omega) h; omega)
  have hF : Nat.Coprime p (p - 1).factorial :=
    (Nat.Prime.coprime_iff_not_dvd hprime).mpr (by
      intro h; have := hprime.dvd_factorial.mp h; omega)
  have h1 : IsCoprime (p : ℤ) (2 : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast h2)
  have h2' : IsCoprime (p : ℤ) ((p - 1).factorial : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hF)
  exact IsCoprime.pow_left (IsCoprime.mul_right h1 (IsCoprime.pow_right h2'))
