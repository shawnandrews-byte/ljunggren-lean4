import Mathlib
open Finset

theorem sum_sq_zmod (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ x : ZMod p, x ^ 2 = 0 := by
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card]; omega

theorem sum_inv_sq_zmod (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := by
  rw [← sum_sq_zmod p hp]
  exact Fintype.sum_bijective _ (inv_involutive (G := ZMod p)).bijective
    (fun x => (x⁻¹) ^ 2) (fun x => x ^ 2) (fun x => rfl)
