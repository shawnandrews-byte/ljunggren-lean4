theorem shape_algebra (q Pf X Y Gb Gc Ga t m : ℤ)
    (h1 : q ^ 4 ∣ X * (Pf + q ^ 3 * (Gb + Gc)) - Y * (Pf + q ^ 3 * Ga))
    (h2 : q ^ 3 ∣ X - Y)
    (h3 : q ∣ Ga - Gb - Gc - t * m) :
    q ^ 4 ∣ (X - Y) * Pf - q ^ 3 * Y * t * m := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨d, hd⟩ := h2
  obtain ⟨e, he⟩ := h3
  refine ⟨k + Y * e - q ^ 2 * d * (Gb + Gc), ?_⟩
  linear_combination hk + q ^ 3 * Y * he - q ^ 3 * (Gb + Gc) * hd
