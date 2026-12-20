theorem cast_factorial_div (p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hk2 : k < p) :
    (((p - 1).factorial / k : ℕ) : ZMod p) = ((p - 1).factorial : ZMod p) * ((k : ZMod p))⁻¹ := by
  have hk_dvd : k ∣ (p - 1).factorial := Nat.dvd_factorial hk1 (by omega)
  obtain ⟨c, hc⟩ := hk_dvd
  have hdiv : (p - 1).factorial / k = c := by
    rw [hc, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
  have hk_ne_zero : (k : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have : p ≤ k := Nat.le_of_dvd (by omega) h
    omega
  rw [hdiv]
  have h1 : (c : ZMod p) * (k : ZMod p) = ((p - 1).factorial : ZMod p) := by
    rw [← Nat.cast_mul, hc, Nat.mul_comm]
  have h2 : (c : ZMod p) = ((p - 1).factorial : ZMod p) * ((k : ZMod p))⁻¹ := by
    field_simp [hk_ne_zero]
    exact h1
  exact h2
