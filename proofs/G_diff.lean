theorem G_diff (s t U : ℤ) (a b : ℕ) (hba : b ≤ a) :
    12 * (((∑ j ∈ Finset.range a, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range b, (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3))
        - (∑ j ∈ Finset.range (a - b), (s * (j : ℤ) + t * (j : ℤ) ^ 2 + U * (j : ℤ) ^ 3)))
        - t * ((a : ℤ) * (b : ℤ) * ((a : ℤ) - (b : ℤ))))
      = 12 * (b : ℤ) * ((a : ℤ) - (b : ℤ)) * (s - t)
        + 3 * U * (((a : ℤ) * ((a : ℤ) - 1)) ^ 2 - ((b : ℤ) * ((b : ℤ) - 1)) ^ 2
            - (((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ) - 1)) ^ 2) := by
  have ha := G_closed s t U a
  have hb := G_closed s t U b
  have hc := G_closed s t U (a - b)
  have e : ((a - b : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
  rw [e] at hc
  linear_combination ha - hb - hc
