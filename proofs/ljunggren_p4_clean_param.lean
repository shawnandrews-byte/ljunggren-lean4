theorem ljunggren_p4_clean_param (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t U : ℤ)
    (hU : (p : ℤ) ∣ U) (hst : (p : ℤ) ∣ s - t)
    (hkey : ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3)))
    (a b : ℕ) (hba : b ≤ a) :
    (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
      - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
  have h1 := ljunggren_p4_param p hp s t U hkey a b hba
  have h2 := ljunggren p hp a b hba
  have h3 := G_diff_dvd p hp s t U hU hst a b hba
  have hsh := shape_algebra (p : ℤ) ((p - 1).factorial : ℤ) ((((a * p).choose (b * p) : ℕ) : ℤ))
    ((a.choose b : ℕ) : ℤ) (∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3))
    (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))
    (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3)) t
    ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) h1 h2 h3
  have hcop : IsCoprime ((p : ℤ) ^ 4) (((p - 1).factorial : ℤ)) := by
    have h := coprime_p_factorial p hp
    have h1' : IsCoprime ((p : ℤ)) (((p - 1).factorial : ℤ)) :=
      (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
    exact h1'.pow_left
  exact clean_algebra (p : ℤ) ((p - 1).factorial : ℤ) ((((a * p).choose (b * p) : ℕ) : ℤ))
    ((a.choose b : ℕ) : ℤ) t ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) hsh (wilson_dvd p) hcop
