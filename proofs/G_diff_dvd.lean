theorem G_diff_dvd (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (s t U : ℤ)
    (hU : (p : ℤ) ∣ U) (hst : (p : ℤ) ∣ s - t) (a b : ℕ) (hba : b ≤ a) :
    (p : ℤ) ∣ ((∑ j ∈ Finset.range a, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range b, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range (a - b), (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3)))
      - t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) := by
  have hid := G_diff s t U a b hba
  obtain ⟨d, hd⟩ := hst
  obtain ⟨u, hu⟩ := hU
  have hp12 : ¬ ((p : ℤ) ∣ 12) := by
    intro hc
    have hn : (p : ℕ) ∣ 12 := by exact_mod_cast hc
    have hle : p ≤ 12 := Nat.le_of_dvd (by norm_num) hn
    interval_cases p <;> simp_all (config := {decide := true})
  have h12 : (p : ℤ) ∣ 12 * ((∑ j ∈ Finset.range a, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range b, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range (a - b), (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
    rw [hid, hd, hu]
    exact ⟨12 * (b : ℤ) * ((a : ℤ) - (b : ℤ)) * d
      + 3 * u * (((a : ℤ) * ((a : ℤ) - 1)) ^ 2 - ((b : ℤ) * ((b : ℤ) - 1)) ^ 2
          - (((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ) - 1)) ^ 2), by ring⟩
  have hpp : Prime ((p : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by exact_mod_cast Fact.out)
  rcases (hpp.dvd_mul.mp h12) with hcase | hcase
  exact absurd hcase hp12
  exact hcase
