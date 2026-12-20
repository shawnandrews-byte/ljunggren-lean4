theorem prod_mp_sub6 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ s t U : ℤ, (p : ℤ) ∣ U ∧ (p : ℤ) ∣ s - t ∧
      (∀ m : ℕ, (p : ℤ) ^ 4 ∣
        (∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1))
          - (((p - 1).factorial : ℤ) + (p : ℤ) ^ 3 * (s * m + t * m ^ 2 + U * m ^ 3))) ∧
      (∀ Qv : ℤ, (Qv : ℚ) = (((p - 1).factorial : ℚ)) ^ 2
            * (∑ k ∈ Finset.range (p - 1), (1 : ℚ) / ((k : ℚ) + 1) ^ 2) →
        Qv = (p : ℤ) ^ 4 * s ^ 2 - 2 * (p : ℤ) * t * ((p - 1).factorial : ℤ)) := by
  obtain ⟨A, B, U, hA, hQ, h⟩ := prod_expand_quad (p - 1)
  have h3 : ∀ x : ℤ, ∃ c : ℤ, ∏ k ∈ Finset.range (p - 1), (x + ((k : ℤ) + 1)) =
      ((p - 1).factorial : ℤ) + A * x + B * x ^ 2 + c * x ^ 3 := by
    intro x
    obtain ⟨c, hc⟩ := h x
    exact ⟨U + c * x, by rw [hc]; ring⟩
  obtain ⟨s, t', hs, ht⟩ := coeffs_dvd p hp A B hA h3
  have hU : (p : ℤ) ∣ U := u_dvd p hp A B U (refl_rel0 p hp A B U h) (refl_rel1 p hp A B U h)
  have hst : (p : ℤ) ∣ s - t' :=
    st_dvd p hp A B s t' hs ht (ab_dvd p A B U hU (refl_rel0 p hp A B U h))
  refine ⟨s, t', U, hU, hst, fun m => ?_, fun Qv hQv => ?_⟩
  · obtain ⟨c, hc⟩ := h ((m : ℤ) * p)
    have hsh : ∏ k ∈ Finset.range (p - 1), ((m : ℤ) * p + (k : ℤ) + 1)
        = ∏ k ∈ Finset.range (p - 1), (((m : ℤ) * p) + ((k : ℤ) + 1)) := by
      apply Finset.prod_congr rfl
      intro k _
      ring
    rw [hsh, hc, hs, ht]
    exact ⟨c * m ^ 4, by ring⟩
  · have hAq : (A : ℚ) = (p : ℚ) ^ 2 * (s : ℚ) := by exact_mod_cast hs
    have hBq : (B : ℚ) = (p : ℚ) * (t' : ℚ) := by exact_mod_cast ht
    have hcast : (Qv : ℚ) = (p : ℚ) ^ 4 * (s : ℚ) ^ 2
        - 2 * (p : ℚ) * (t' : ℚ) * (((p - 1).factorial : ℚ)) := by
      rw [hQv, hQ, hAq, hBq]
      ring
    exact_mod_cast hcast
