theorem factorial_sq_mul_harmonic (p : ℕ) (hp : 1 ≤ p) :
    (2 * ((p - 1).factorial : ℚ) ^ 2) * harmonic (p - 1) =
      (p : ℚ) * ((∑ k ∈ Finset.Ico 1 p, ((p - 1).factorial / k) * ((p - 1).factorial / (p - k)) : ℕ) : ℚ) := by
  have h1 : 2 * ((p - 1).factorial : ℚ) ^ 2 * harmonic (p - 1) =
      ((p - 1).factorial : ℚ) ^ 2 * (2 * harmonic (p - 1)) := by ring
  rw [h1, two_mul_harmonic p hp, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Ico] at hk
  have hk1 : 1 ≤ k := hk.1
  have hk2 : k < p := hk.2
  have hp1 : 1 ≤ p - k := by omega
  have hkp : p - k ≤ p := by omega
  have hdvd1 : k ∣ (p - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hdvd2 : (p - k) ∣ (p - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hne1 : (k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk1
  have hne2 : ((p - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0 < p - k)
  rw [Nat.cast_mul, Nat.cast_div hdvd1 (by exact_mod_cast (Nat.ne_of_gt hk1)),
    Nat.cast_div hdvd2 (by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < p - k)))]
  ring
