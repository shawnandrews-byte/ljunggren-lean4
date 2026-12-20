theorem sum_inv_reflect (p : ℕ) :
    ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ = ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ℚ)⁻¹ := by
  apply Finset.sum_nbij' (fun k => p - k) (fun k => p - k)
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    show p - (p - k) = k
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    show p - (p - k) = k
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    have h : p - (p - k) = k := by omega
    simp only [h]
