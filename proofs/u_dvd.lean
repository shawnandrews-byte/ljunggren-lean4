theorem u_dvd (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (A B U : ℤ)
    (h0 : ∃ c : ℤ, A - B * (p : ℤ) + U * (p : ℤ) ^ 2 = c * (p : ℤ) ^ 3)
    (h1 : ∃ c : ℤ, 3 * A - 3 * B * (p : ℤ) + 9 * U * (p : ℤ) ^ 2 = c * (p : ℤ) ^ 3) :
    (p : ℤ) ∣ U := by
  obtain ⟨c0, hc0⟩ := h0
  obtain ⟨c1, hc1⟩ := h1
  have hp2 : ((p : ℤ)) ^ 2 ≠ 0 := by positivity
  have h6 : 6 * U = (p : ℤ) * (c1 - 3 * c0) := by
    apply mul_left_cancel₀ hp2
    linear_combination hc1 - 3 * hc0
  have hdvd : (p : ℤ) ∣ 6 * U := ⟨c1 - 3 * c0, h6⟩
  have hpp : Prime ((p : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by exact_mod_cast Fact.out)
  have h2 : ¬(p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have hp' : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  have h3 : ¬(p : ℤ) ∣ 3 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    have hp' : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  have h6' : (p : ℤ) ∣ 2 * (3 * U) := by
    have : (2 : ℤ) * (3 * U) = 6 * U := by ring
    rw [this]; exact hdvd
  rcases hpp.dvd_mul.mp h6' with h2d | h3U
  · exact absurd h2d h2
  · rcases hpp.dvd_mul.mp h3U with h3d | hU
    · exact absurd h3d h3
    · exact hU
