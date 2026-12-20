theorem ljunggren_p4 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ s t U : ℤ, ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ (((a * p).choose (b * p) : ℕ) : ℤ)
          * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * ((∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3)) + (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))))
        - ((a.choose b : ℕ) : ℤ) * (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3))) := by
  obtain ⟨s, t, U, hkey⟩ := prod_mp_sub4 p hp
  refine ⟨s, t, U, fun a b hba => ?_⟩
  have hmul := ljunggren_p4_mul p hp s t U hkey a b hba
  have h2 : IsCoprime ((p : ℤ) ^ 4) (((p - 1).factorial : ℤ)) := by
    have h := coprime_p_factorial p hp
    have h1 : IsCoprime ((p : ℤ)) (((p - 1).factorial : ℤ)) :=
      (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp h)
    exact h1.pow_left
  exact (h2.pow_right).dvd_of_dvd_mul_right hmul
