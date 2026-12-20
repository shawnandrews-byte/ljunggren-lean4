theorem harmonic_eq_sum_Ico (p : ℕ) (hp : 1 ≤ p) :
    harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  have h : Finset.Icc 1 (p - 1) = Finset.Ico 1 p := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h]
