# Novelty check (2026-12-19)

Searched for prior Lean formalizations of Ljunggren's congruence and of any mod p^4
refinement. Pages read, and what they say:

- github.com/rabidlorax/math, MathInfra/FormalizedElsewhere/Wolstenholme.lean,
  commit 8a49420 of 2026-11-22 ("Add Wolstenholme's theorem, Ljunggren's congruence
  and Fermat quotients"). Public, sorry-free, axiom-checked:
    choose_mul_modEq_choose_cube (hp : p.Prime) (h5 : 5 <= p) (a b : N) :
        (a * p).choose (b * p) = a.choose b [MOD p ^ 3]
    choose_mul_modEq_choose_sq   (hp : p.Prime) (a b : N) :
        (a * p).choose (b * p) = a.choose b [MOD p ^ 2]      -- all primes
  => our mod-p^3 theorem is NOT a first. The p^2 version there is stronger than ours
  (no p >= 5 hypothesis). No p^4 statement in the file ("p ^ 4" does not occur).
- github.com/leanprover-community/mathlib4/pull/29675 "feat(Wolstenholme): new file":
  CLOSED, not merged, head repo deleted 2026-09-18. One declaration,
  Nat.Prime.two_mul_sub_one_choose_sub_one_modEq_one. No p^4.
- github.com/google-deepmind/formal-conjectures: README mentions neither Ljunggren
  nor Wolstenholme.
- github.com/facebookresearch/atlas-lean: ChoosePowMulModEq.lean has a Lucas-type
  congruence mod p only; ChooseAddModEqPrime.lean mod l only. The recursive tree
  exceeded the fetch size limit, so the listing is PARTIAL -- a private Ljunggren
  lemma there is neither confirmed nor excluded.
- leansearch.net and the Lean Zulip archive: pages load only their JS shell, no
  results readable. Not evidence either way.

Conclusion: claim no priority for mod p^3. The mod p^4 refinement and the universal
ab(a-b) shape (Theorem ljunggren_p4_clean) are not found in any source read, but the
atlas-lean listing gap and the unreadable Zulip archive bound that claim.
