theorem choose_mul_W_eq (p : ℕ) (hp : 1 ≤ p) (a b : ℕ) (hba : b ≤ a) :
    (a * p).choose (b * p)
        * ((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1))
          * ∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1))
      = a.choose b * ∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) := by
  have hab : b + (a - b) = a := by omega
  have hle : b * p ≤ a * p := Nat.mul_le_mul_right p hba
  have hsub : a * p - b * p = (a - b) * p := by rw [← Nat.sub_mul]
  have h1 := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hba
  have e1 := factorial_mul_eq p hp a
  have e2 := factorial_mul_eq p hp b
  have e3 := factorial_mul_eq p hp (a - b)
  have hp2 : p ^ a = p ^ b * p ^ (a - b) := by rw [← pow_add, hab]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p ^ a * (b.factorial * (a - b).factorial) by positivity)
  calc p ^ a * (b.factorial * (a - b).factorial) * ((a * p).choose (b * p) * ((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)) * ∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)))
      = (a * p).choose (b * p) * (p ^ b * b.factorial * ∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)) * (p ^ (a - b) * (a - b).factorial * ∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)) := by rw [hp2]; ring
    _ = (a * p).choose (b * p) * (b * p).factorial * ((a - b) * p).factorial := by rw [e2, e3]
    _ = (a * p).factorial := h1
    _ = p ^ a * a.factorial * ∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) := e1
    _ = p ^ a * (a.choose b * b.factorial * (a - b).factorial) * ∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) := by rw [h2]
    _ = p ^ a * (b.factorial * (a - b).factorial) * (a.choose b * ∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1)) := by ring
