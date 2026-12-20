theorem prod_mp_sub5 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ s t U : ℤ, (p : ℤ) ∣ U ∧ (p : ℤ) ∣ s - t ∧ ∀ m : ℕ, (p : ℤ) ^ 4 ∣
      (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
        - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3)) := by
  obtain ⟨A, B, U, hA, h⟩ := prod_expand4 (p - 1)
  have h3 : ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range (p - 1), (x + ((k : ℤ) + 1)) =
      ((p - 1).factorial : ℤ) + A * x + B * x ^ 2 + c * x ^ 3 := by
    intro x
    obtain ⟨c, hc⟩ := h x
    exact ⟨U + c * x, by rw [hc]; ring⟩
  obtain ⟨s, t', hs, ht⟩ := coeffs_dvd p hp A B hA h3
  have hU : (p : ℤ) ∣ U := u_dvd p hp A B U (refl_rel0 p hp A B U h) (refl_rel1 p hp A B U h)
  have hst : (p : ℤ) ∣ s - t' :=
    st_dvd p hp A B s t' hs ht (ab_dvd p A B U hU (refl_rel0 p hp A B U h))
  refine ⟨s, t', U, hU, hst, fun m => ?_⟩
  obtain ⟨c, hc⟩ := h ((m : ℤ) * p)
  have hsh : ∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1)
      = ∏ k ∈ Finset.range (p - 1), (((m : ℤ) * p) + ((k : ℤ) + 1)) := by
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [hsh, hc, hs, ht]
  exact ⟨c * m ^ 4, by ring⟩
