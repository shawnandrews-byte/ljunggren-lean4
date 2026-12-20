theorem wilson_dvd (p : ℕ) [Fact p.Prime] :
    (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have h := ZMod.wilsons_lemma p
  simp [h]
