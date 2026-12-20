theorem ljunggren_p4_clean (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ t : ℤ, ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
        - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
  obtain ⟨t, hsh⟩ := ljunggren_p4_shape p hp
  refine ⟨t, fun a b hba => ?_⟩
  have hcop : IsCoprime ((p : ℤ) ^ 4) (((p - 1).factorial : ℤ)) := by
    have h := coprime_p_factorial p hp
    have h1 : IsCoprime ((p : ℤ)) (((p - 1).factorial : ℤ)) :=
      (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
    exact h1.pow_left
  have h1 := clean_algebra (p : ℤ) ((p - 1).factorial : ℤ)
    (((a * p).choose (b * p) : ℕ) : ℤ) ((a.choose b : ℕ) : ℤ) t
    ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))
    (hsh a b hba) (wilson_dvd p) hcop
  have h2 : (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
    have h3 : (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))))
        = (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) + (p : ℤ) ^ 3 * ((a.choose b : ℕ) : ℤ) * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) := by ring
    rw [h3]
    have h4 : (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) + (p : ℤ) ^ 3 * ((a.choose b : ℕ) : ℤ) * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) := by
      have h5 : (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) + (p : ℤ) ^ 3 * ((a.choose b : ℕ) : ℤ) * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))
          = (((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by ring
      rw [h5]
      exact h1
    exact h4
  exact h2
