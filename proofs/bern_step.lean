theorem bern_step (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t Qv beta delta : ℤ)
    (hQ : Qv = (p : ℤ) ^ 4 * s ^ 2 - 2 * (p : ℤ) * t * ((p - 1).factorial : ℤ))
    (hw : (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1)
    (hG : (p : ℤ) ^ 2 ∣ 3 * delta * Qv
        - 2 * (p : ℤ) * beta * ((p - 1).factorial : ℤ) ^ 2) :
    (p : ℤ) ∣ 3 * delta * t - beta := by
  obtain ⟨k, hk⟩ := hG
  obtain ⟨w, hw'⟩ := hw
  rw [hQ] at hk
  have hp0 : ((p : ℤ)) ≠ 0 := by positivity
  have hkey : 2 * ((p - 1).factorial : ℤ) * (3 * delta * t + beta * ((p - 1).factorial : ℤ))
      = (p : ℤ) * (3 * delta * (p : ℤ) ^ 2 * s ^ 2 - k) := by
    apply mul_left_cancel₀ hp0
    linear_combination -hk
  have hpp : Prime ((p : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by exact_mod_cast Fact.out)
  have hdvd : (p : ℤ) ∣ 2 * ((p - 1).factorial : ℤ)
      * (3 * delta * t + beta * ((p - 1).factorial : ℤ)) :=
    ⟨3 * delta * (p : ℤ) ^ 2 * s ^ 2 - k, hkey⟩
  have h2 : ¬ ((p : ℤ) ∣ 2) := by
    intro hc
    have := Int.le_of_dvd (by norm_num) hc
    omega
  have hP : ¬ ((p : ℤ) ∣ ((p - 1).factorial : ℤ)) := by
    intro hc
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub ⟨w, hw'⟩ hc
      simpa using this
    have := Int.le_of_dvd (by norm_num) h1
    omega
  rcases hpp.dvd_mul.mp hdvd with h | h
  · rcases hpp.dvd_mul.mp h with h' | h'
    · exact absurd h' h2
    · exact absurd h' hP
  · obtain ⟨c, hc⟩ := h
    exact ⟨c - beta * w, by linear_combination hc - beta * hw'⟩
