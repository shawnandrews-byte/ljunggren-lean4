theorem ab_dvd (p : ℕ) (A B U : ℤ) (hU : (p : ℤ) ∣ U)
    (h0 : ∃ c : ℤ, A - B * (p : ℤ) + U * (p : ℤ) ^ 2 = c * (p : ℤ) ^ 3) :
    (p : ℤ) ^ 3 ∣ A - B * (p : ℤ) := by
  obtain ⟨c, hc⟩ := h0
  obtain ⟨u, hu⟩ := hU
  use c - u
  have h1 : (U : ℤ) = (p : ℤ) * u := hu
  have h2 : (U : ℤ) * (p : ℤ) ^ 2 = (p : ℤ) ^ 3 * u := by
    rw [h1]; ring
  linarith
