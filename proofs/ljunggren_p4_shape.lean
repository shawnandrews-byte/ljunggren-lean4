theorem ljunggren_p4_shape (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ t : ℤ, ∀ a b : ℕ, b ≤ a →
      (p : ℤ) ^ 4 ∣ ((((a * p).choose (b * p) : ℕ) : ℤ) - ((a.choose b : ℕ) : ℤ)) * ((p - 1).factorial : ℤ)
        - (p : ℤ) ^ 3 * ((a.choose b : ℕ) : ℤ) * t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) := by
  obtain ⟨s, t, U, hU, hst, hkey⟩ := prod_mp_sub5 p hp
  refine ⟨t, fun a b hba => ?_⟩
  have h1 := ljunggren_p4_param p hp s t U hkey a b hba
  have h2 := ljunggren p hp a b hba
  have h3 := G_diff_dvd p hp s t U hU hst a b hba
  exact shape_algebra (p : ℤ) ((p - 1).factorial : ℤ) (((a * p).choose (b * p) : ℕ) : ℤ)
    ((a.choose b : ℕ) : ℤ) (∑ j ∈ Finset.range b, (s * j + t * j ^ 2 + U * j ^ 3))
    (∑ j ∈ Finset.range (a - b), (s * j + t * j ^ 2 + U * j ^ 3))
    (∑ j ∈ Finset.range a, (s * j + t * j ^ 2 + U * j ^ 3)) t
    ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))) h1 h2 h3
