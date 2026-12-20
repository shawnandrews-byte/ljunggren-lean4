theorem sum_inv_mul_inv_sub_Ico (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ * (((p - k : ℕ) : ZMod p))⁻¹ = 0 := by
  have h_main : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ * (((p - k : ℕ) : ZMod p))⁻¹ =
      ∑ k ∈ Finset.Ico 1 p, -(((k : ZMod p))⁻¹ ^ 2) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk2 : k < p := (Finset.mem_Ico.mp hk).2
    have hsub : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      have : (p : ZMod p) = 0 := ZMod.natCast_self p
      have : ((p - k : ℕ) : ZMod p) = (p : ZMod p) - (k : ZMod p) := by
        rw [Nat.cast_sub (by omega : k ≤ p)]
      rw [this, ZMod.natCast_self p, zero_sub]
    rw [hsub]
    have hinv : (-(k : ZMod p))⁻¹ = -((k : ZMod p))⁻¹ := by
      rw [neg_inv]
    rw [hinv]
    ring
  rw [h_main]
  rw [Finset.sum_neg_distrib]
  rw [sum_inv_sq_Ico p hp]
  simp
