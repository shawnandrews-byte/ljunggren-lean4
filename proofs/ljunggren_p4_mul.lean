theorem ljunggren_p4_mul (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t U : ℤ)
    (hkey : ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3))) (a b : ℕ) (hba : b ≤ a) :
    (p : ℤ) ^ 4 ∣ ((((a * p).choose (b * p) : ℕ) : ℤ)
        * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * ((∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3)) + (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))))
      - ((a.choose b : ℕ) : ℤ) * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3))))
      * ((p - 1).factorial : ℤ) ^ (a + 1) := by
  have hab : b + (a - b) = a := by omega
  have hpow : ((p - 1).factorial : ℤ) ^ a = ((p - 1).factorial : ℤ) ^ b * ((p - 1).factorial : ℤ) ^ (a - b) := by
    rw [← pow_add, hab]
  have hx1 : (p : ℤ) ^ 4 ∣ ((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * ((p - 1).factorial : ℤ) - ((p - 1).factorial : ℤ) ^ b * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3))) := by
    have h := W_congr4 p hp s t U hkey b
    convert h using 1; ring
  have hx2 : (p : ℤ) ^ 4 ∣ ((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * ((p - 1).factorial : ℤ) - ((p - 1).factorial : ℤ) ^ (a - b) * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))) := by
    have h := W_congr4 p hp s t U hkey (a - b)
    convert h using 1; ring
  have hx3 : (p : ℤ) ^ 4 ∣ ((∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * ((p - 1).factorial : ℤ) - ((p - 1).factorial : ℤ) ^ a * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3))) := by
    have h := W_congr4 p hp s t U hkey a
    convert h using 1; ring
  have hex : (((a * p).choose (b * p) : ℕ) : ℤ) * (((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) * ((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ)) = ((a.choose b : ℕ) : ℤ) * ((∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) (choose_mul_W_eq p (by omega) a b hba)
  have key := p4_algebra (p : ℤ) ((p - 1).factorial : ℤ) (((p - 1).factorial : ℤ) ^ a) (((p - 1).factorial : ℤ) ^ b) (((p - 1).factorial : ℤ) ^ (a - b)) (∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3)) (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3)) (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3)) (((a * p).choose (b * p) : ℕ) : ℤ) ((a.choose b : ℕ) : ℤ) ((∏ j ∈ Finset.range b, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) ((∏ j ∈ Finset.range (a - b), ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) ((∏ j ∈ Finset.range a, ∏ k ∈ Finset.range (p - 1), (j * p + k + 1) : ℕ) : ℤ) hpow hx1 hx2 hx3 hex
  convert key using 2; ring
