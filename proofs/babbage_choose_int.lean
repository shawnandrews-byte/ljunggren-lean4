theorem babbage_choose_int (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (p : ℤ) ^ 2 ∣ ((2 * p - 1).choose (p - 1) : ℤ) - 1 := by
  rcases (by omega : p = 3 ∨ p = 4 ∨ 5 ≤ p) with h | h | h
  · subst h; decide
  · subst h; exact absurd (Fact.out : Nat.Prime 4) (by norm_num)
  · exact (dvd_trans (by exact pow_dvd_pow (p : ℤ) (by norm_num : 2 ≤ 3)) (wolstenholme_choose_int p h))
