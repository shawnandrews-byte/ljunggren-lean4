theorem ljunggren_p4_bernoulli (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (Qv beta delta : ℤ)
    (hQdef : (Qv : ℚ) = (((p - 1).factorial : ℚ)) ^ 2
      * (∑ k ∈ Finset.range (p - 1), (1 : ℚ) / ((k : ℚ) + 1) ^ 2))
    (hG : (p : ℤ) ^ 2 ∣ 3 * delta * Qv
      - 2 * (p : ℤ) * beta * ((p - 1).factorial : ℤ) ^ 2) :
    ∃ t : ℤ, ((p : ℤ) ∣ 3 * delta * t - beta) ∧ ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
        - ((a.choose b : ℕ) : ℤ) * (1 - (p : ℤ) ^ 3 * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ)))) := by
  obtain ⟨s, t, U, hU, hst, hkey, hQid⟩ := prod_mp_sub6 p hp
  refine ⟨t, ?_, fun a b hba => ljunggren_p4_clean_param p hp s t U hU hst hkey a b hba⟩
  exact bern_step p hp s t Qv beta delta (hQid Qv hQdef) (wilson_dvd p) hG
