theorem ljunggren (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (a b : ℕ) (hba : b ≤ a) :
    (p : ℤ) ^ 3 ∣ (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) := by
  have hkey : (((a * p).choose (b * p) : ℕ) : ℤ) * ((((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) * (((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ))) = ((a.choose b : ℕ) : ℤ) * (((∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) (choose_mul_W_eq p (by omega) a b hba)
  have hab : b + (a - b) = a := by omega
  have hWbc : (p : ℤ) ^ 3 ∣ (((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) * (((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) - ((p - 1).factorial : ℤ) ^ a := by
    have h1 := W_congr p hp b
    have h2 := W_congr p hp (a - b)
    have h3 : (p : ℤ) ^ 3 ∣ (((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * (((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ))) - ((p - 1).factorial : ℤ) ^ b * ((p - 1).factorial : ℤ) ^ (a - b) := by
      exact dvd_mul_sub_mul h1 h2
    have h4 : ((p - 1).factorial : ℤ) ^ b * ((p - 1).factorial : ℤ) ^ (a - b) = ((p - 1).factorial : ℤ) ^ a := by
      rw [← pow_add, hab]
    rwa [h4] at h3
  have hmain : (p : ℤ) ^ 3 ∣ ((((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ)) * ((p - 1).factorial : ℤ) ^ a := by
    have d1 := Dvd.dvd.mul_left hWbc ((((a * p).choose (b * p) : ℕ) : ℤ))
    have d2 := Dvd.dvd.mul_left (W_congr p hp a) (((a.choose b : ℕ) : ℤ))
    have h5 := dvd_sub d2 d1
    rw [mul_sub, mul_sub, hkey] at h5
    convert h5 using 1
    ring
  have h2 : IsCoprime ((p : ℤ) ^ 3) (((p - 1).factorial : ℤ)) := by
    have h3 := coprime_p_factorial p hp
    have h4 : IsCoprime ((p : ℤ) ^ 3) (((p - 1).factorial : ℤ) ^ 3) := h3
    exact (IsCoprime.pow_right_iff (by norm_num : 0 < 3)).mp h4
  exact h2.pow_right.dvd_of_dvd_mul_right hmain
