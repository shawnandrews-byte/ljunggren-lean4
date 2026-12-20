theorem dvd_pair_sum (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    p ∣ ∑ k ∈ Finset.Ico 1 p, ((p - 1).factorial / k) * ((p - 1).factorial / (p - k)) := by
  have h1 : ((∑ k ∈ Finset.Ico 1 p, ((p - 1).factorial / k) * ((p - 1).factorial / (p - k)) : ℕ) : ZMod p) = 0 := by
    push_cast
    have h2 : ∀ k ∈ Finset.Ico 1 p,
        (((p - 1).factorial / k : ℕ) : ZMod p) * (((p - 1).factorial / (p - k) : ℕ) : ZMod p)
        = ((p - 1).factorial : ZMod p) * ((k : ZMod p))⁻¹ * (((p - 1).factorial : ZMod p) * (((p - k : ℕ) : ZMod p))⁻¹) := by
      intro k hk
      have hk1 : 1 ≤ k := Finset.mem_Ico.mp hk |>.1
      have hk2 : k < p := Finset.mem_Ico.mp hk |>.2
      have hpk1 : 1 ≤ (p - k : ℕ) := by omega
      have hpk2 : (p - k : ℕ) < p := by omega
      rw [cast_factorial_div p k hk1 hk2, cast_factorial_div p (p - k) hpk1 hpk2]
    rw [Finset.sum_congr rfl h2]
    have h3 : ∀ k ∈ Finset.Ico 1 p,
        ((p - 1).factorial : ZMod p) * ((k : ZMod p))⁻¹ * (((p - 1).factorial : ZMod p) * (((p - k : ℕ) : ZMod p))⁻¹)
        = ((p - 1).factorial : ZMod p) * ((p - 1).factorial : ZMod p) * (((k : ZMod p))⁻¹ * (((p - k : ℕ) : ZMod p))⁻¹) := by
      intro k _
      ring
    rw [Finset.sum_congr rfl h3]
    rw [← Finset.mul_sum]
    rw [sum_inv_mul_inv_sub_Ico p hp]
    ring
  have h2 : (p : ZMod p) = 0 := ZMod.natCast_self p
  rw [← ZMod.natCast_eq_zero_iff]
  exact h1
