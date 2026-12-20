theorem sum_inv_sq_Ico (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ ^ 2 = 0 := by
  have h1 : ∑ k ∈ Finset.range p, ((k : ZMod p))⁻¹ ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 :=
    sum_range_cast_zmod p (fun x => (x⁻¹) ^ 2)
  have h2 : ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := sum_inv_sq_zmod p hp
  have h3 : ∑ k ∈ Finset.range p, ((k : ZMod p))⁻¹ ^ 2 = 0 := by rw [h1, h2]
  have h4 : (1 : ℕ) ≤ p := by omega
  have h5 : ∑ k ∈ Finset.range 1, ((k : ZMod p))⁻¹ ^ 2 = 0 := by
    simp
  have h6 : ∑ k ∈ Finset.range 1, ((k : ZMod p))⁻¹ ^ 2 + ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p))⁻¹ ^ 2 =
      ∑ k ∈ Finset.range p, ((k : ZMod p))⁻¹ ^ 2 :=
    Finset.sum_range_add_sum_Ico _ h4
  rw [h5] at h6
  simp only [zero_add] at h6
  rw [h6, h3]
