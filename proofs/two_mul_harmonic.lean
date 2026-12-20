theorem two_mul_harmonic (p : ℕ) (hp : 1 ≤ p) :
    2 * harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, (p : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)) := by
  have h1 : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ := harmonic_eq_sum_Ico p hp
  have h2 : ∑ k ∈ Finset.Ico 1 p, (k : ℚ)⁻¹ = ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ℚ)⁻¹ := sum_inv_reflect p
  have h3 : harmonic (p - 1) = ∑ k ∈ Finset.Ico 1 p, ((p - k : ℕ) : ℚ)⁻¹ := h1.trans h2
  have h4 : 2 * harmonic (p - 1) = harmonic (p - 1) + harmonic (p - 1) := by ring
  rw [h4, congrArg₂ (· + ·) h1 h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Ico] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk1
  have hsub_le : k ≤ p := by omega
  have hs : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := by
    rw [Nat.cast_sub hsub_le]
  have hpk : (p : ℚ) - (k : ℚ) ≠ 0 := by
    rw [← hs]
    have : (p - k : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  have hsum : ((p - k : ℕ) : ℚ) + (k : ℚ) = (p : ℚ) := by
    rw [hs]; ring
  field_simp [hk0, hpk]
  rw [← hsum]
