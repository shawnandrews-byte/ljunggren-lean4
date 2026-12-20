theorem sum_range_cast_zmod (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) :
    ∑ k ∈ Finset.range p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
  apply Finset.sum_nbij' (fun k : ℕ => (k : ZMod p)) (fun x : ZMod p => x.val)
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact Finset.mem_univ _
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact ZMod.val_cast_of_lt hk
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro k _
    rfl
