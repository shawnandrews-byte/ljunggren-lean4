# Responses to review comments (2026-12-19)

All eight comments were accepted; seven were factual errors or unsupported claims on our
side. No comment was rebutted.

**#1 Abstract conflated our proof's independence from Bernoulli theory with Mathlib's
coverage.** Correct: Mathlib does have `bernoulli`, `vonStaudt_clausen` and
`padicValRat_bernoulli`; only Kummer's congruence is absent. Abstract now separates the
two statements and names Kummer as the missing item.

**#2 Abstract misstated the dependency structure.** Correct and material: harmonic
Wolstenholme (p^2 | num H_{p-1}) is an INPUT to the key lemma, since it supplies
p^2 | e_{p-2}; it is not a corollary. Abstract now says so. Babbage: the chain gives
p >= 5 by weakening the modulus; p = 3 is a separate finite check (`decide` in the Lean
source), p = 2 is false. Stated.

**#3 Abstract's denominator for proof-body attribution was wrong.** Correct. The file
has 58 theorems = 2 base lemmas (supervising model, never submitted to the quantized
model) + a 56-lemma generation cohort (52 quantized model, 4 supervising model). The
abstract now gives both denominators: 52 of 56 in the cohort, 52 of 58 in the file. A
`NBASE` macro was added to the number-generation script so the base count is derived,
not typed.

**#4 Introduction overstated the integer-only scope.** Correct. The coefficient
divisibility lemma uses a harmonic identity over Q and a power sum over Z/p, and the
Section 5.2 identity involves sum 1/k^2 over Q. Contribution 2 now delimits exactly
which parts are integral, and claims only that the p-adic content never leaves Z.

**#5 Formal interface of Theorem 8 was unclear.** Correct. The hypothesis
characterising Q is a cast equality in Q, not an integer sum of exact quotients
sum (P/k)^2. The paper now quotes the Lean hypothesis verbatim, notes both
formulations determine the same Q, says which was chosen and why, and states that
integrality of Q is a consequence of the hypothesis being satisfiable rather than an
assertion. No p-adic valuation on Q appears anywhere in the development.

**#7 Ablation protocol underspecified.** Both sub-questions now answered explicitly in
the text, and both answers are favourable: (a) the context for each lemma consists of
the ACCEPTED proofs of all preceding lemmas, read from the completed development, so a
lemma that exhausts its rounds leaves later contexts unchanged and each lemma is an
independent trial at a fixed goal (`loop_ablate.py` reads `proofs/`); (b) all 3
repetitions of both conditions used the single final hint set, with no hint revised
between repetitions. The harmonic-stage hint-revision confound applies ONLY to the
development attempt counts in Table 1, not to the ablation; the threats-to-validity
paragraph previously implied otherwise and has been rewritten.

**#8 "Hint form mattered more than length" was unsupported.** Correct: n = 1, and the
rewrite changed form, specificity and length together, while the ablation varies only
presence. The claim is withdrawn. The passage now reports the single observation,
including the actual cause of the original failure (a prose hint containing an
exploratory aside, which the model reproduced, tripping the forbidden-token guard), and
states that separating form from length would need an ablation over hint formats that
we have not run.

**#9 Check count did not match the stated domain.** Correct: our script ranges over
a >= 1, giving 13 primes x 35 pairs = 455; the stated domain "a <= 7" implies 468. The
domain is now stated as 1 <= a <= 7, 0 <= b <= a, with a note that a = 0 is covered by
the formal statement, where both sides reduce to 1. The same correction was applied to
the 572-instance check of eq (5) (1 <= a <= 8).

**#10 Theorem 8 did not connect its witness to tau_p.** Correct. Two remarks added: in
the formal proof the witness comes from the same construction that supplies tau_p, so it
is tau_p, though this is a property of the construction and not part of the statement;
and independently, the case (a,b) = (2,1) forces any admissible witness to agree with
tau_p modulo p, since 4 p^3 (t - t') = 0 mod p^4 and p >= 5.

# Second review round (2026-12-19)

Thirteen comments. All accepted; none rebutted. Every figure quoted by the reviewers was
re-derived from the artifacts before editing (`hint_stats.py`, `ledger_audit.py`,
`prov2.py`, `split_audit.py`, `spear.py`, `ctx.py`, all saved in the run dir).

**E1 Theorem 7 / tau_p not verifiably explicit.** Correct, and the most serious comment
of the round. `ljunggren_p4_clean` is stated `exists t : Z, forall a b, ...`; tau_p is a
bound witness, not a defined constant, and NO elementary symmetric function occurs
anywhere in the development (verified: no `Finset.esymm`, no `Multiset.esymm`). The
identification tau_p = e_{p-3}/p was informal and the paper presented it as explicit.
Theorem 7 is now stated with the existential, its Lean signature is printed verbatim,
and a new paragraph separates what is certified from what is not. Two things are
recovered: the lemma supplying the coefficient (`prod_expand_quad`) pins it UNIQUELY
rather than existentially, since alongside A = P*H it states P^2*sum 1/k^2 = A^2 - 2BP
and P != 0 determines A and B outright; and that characterisation is itself the
classical identity behind B = e_{p-3}, via e_{p-1-k} = P*e_k(1/x) at k = 2. The
equivalence is standard but remains informal here. Uniqueness mod p via (a,b) = (2,1) is
also stated. Mathlib does have Vieta and esymm, so closing this formally is possible but
was not attempted; it is recorded as unproved rather than implied.

**E2/Theorem 8 phrasing.** Accepted. Theorem 8's conclusion is now written out with the
free parameter t in both conjuncts instead of referring to "the conclusion of Theorem 7",
which was incoherent once Theorem 7 bound its own witness. A convention for congruences
with rational right-hand sides (denominator prime to p, cleared to the integer form the
Lean uses) is stated at the same place.

**C1 Positioning against LM theorem-proving literature.** Correct: "established practice"
cited nobody. Section 6 now cites LeanDojo (premise retrieval, programmatic Lean
interface), Draft-Sketch-Prove (decomposition into sketched subgoals, which is what a
`calc`-skeleton hint does) and DeepSeek-Prover (open-weights provers on synthetic data),
says our workflow SHARES premise retrieval, feedback repair and sketching, and claims
none of them. Contribution 4 is reframed as a documented case study; only two
distinctions are kept: ~3 bits per weight on one workstation, and a connected
multi-lemma development rather than independent benchmark goals.

**Advance fixing of statements and hints.** Correct, and this was a real overstatement:
52/56 is an in-sample figure. The abstract now says statements and hints were "drafted
in advance and revised during development in response to observed failures; the hint
ablation used the final hint set, frozen".

**Wilson's theorem outside the stated scope.** Correct. `wilson_dvd` (built on
`ZMod.wilsons_lemma`, line 791) is invoked inside `ljunggren_p4_clean` at line 863, so
the main result does leave Z. Contribution 2 now lists it, and the Section 3 inventory
says Sections 5.1 and 5.2, not 5.2 alone.

**D3 Scope of the ablation re-run.** Correct. No whole-file hint-free run exists;
`ablation_summary.json` records `total: 29`. "Re-ran the entire file" is now "re-ran the
29 lemmas of the mod-p^3 development", with an explicit sentence that no whole-file run
was made. The 13.5 hours is now stated as the 2 x 3 x 29 ablation runs and nothing else,
and both time figures are relabelled model generation time (sums of logged per-attempt
generation seconds), not wall clock: they exclude Lean compilation.

**Context policy in the two experiments.** The two descriptions did conflict, and the
favourable answer is that the policy is identical: `context()` in `loop.py` and
`loop_ablate.py` are textually identical (verified by diff), and both concatenate the
base file plus the full ACCEPTED proof bodies of preceding lemmas, with a `sorry` stub
for any not yet proved. So preceding lemmas appear as full bodies, not signatures, in
both. Section 4 now states this, plus: hints are not part of the context, comments in
accepted bodies are retained, feedback does not accumulate across rounds (each round
carries the previous attempt's diagnostics only), and truncation never arose - the whole
development is ~50 KB of Lean, on the order of 1.6e4 tokens against a 98,304-token
window, and the driver contains no truncation logic.

**Ablation does not cover the p^4 refinement.** Correct and material. The abstract and
Section 7 now scope the result to the 29 mod-p^3 lemmas and say the p^4 refinement was
never ablated. Section 4 reports the per-part hint lengths, which confirm the reviewer's
figures exactly: p^3 mean 91 / median 74; p^4 mean 155 / median 137; single 666-word
hint for `ljunggren_p4_mul`; and all four supervisor-written bodies lie in the p^4 part.

**Table 1 attempt assignment.** Correct, including the inference about where the fourteen
rounds went. The ledger shows `p4_algebra` with 0 records and `ljunggren_p4_mul` with 15,
succeeding at 15. The rule is now stated in the caption and in a new paragraph: attempts
are charged to the declaration name the driver logged them under, so a row includes
attempts made before a restatement. The split for `ljunggren_p4_mul` is 14 + 1, and the
boundary is locatable independently of the narrative, since the first reply to invoke
`p4_algebra` is attempt 15. On the cancellation identity the anecdote WAS overstated:
`choose_mul_W_eq` has exactly two records, attempt 1 rejected with the logged diagnostic
`forbidden token: sorry` and attempt 2 successful. "Resisted repair" is replaced by a
single rejection.

**Table 1 hint-length column.** Accepted. The caption now says word count is descriptive
and does not measure the guidance a lemma required, with the correlations: rho = 0.07
(p = 0.61) over all 56, rho = -0.18 (p = 0.34) within mod-p^3. We also report the one
figure the reviewer did not quote, rho = 0.54 (p = 0.004) within p^4, and note it is
confounded, since longer hints were written for lemmas already expected to be hard.

**Uncited reference [2].** Correct. Straub's q-analogue is now cited in Section 1 beside
(1) as a known generalisation we do not formalize.

**Section ordering.** Accepted in its lighter form: rather than moving Section 5, an
"Organisation" paragraph at the end of Section 1 tells a reader following the mathematics
to go from Section 2 straight to Section 5, noting Sections 3 and 4 are independent of
that line.

**Abstract contents.** Accepted. The corollary list is condensed, the section
cross-references are gone from the abstract, the congruence is identified as classical
with the contribution being its formalization in the first paragraph, and the ablation
now appears with its result and its scope.

## Provenance audit (prompted by E1, not requested by any comment)

Checking E1 I found the accepted `ljunggren_p4_mul` body matched no logged attempt and
briefly thought the 52/56 attribution was wrong. That was my own error: the transcript's
`lean` field holds Lean's OUTPUT, not the submitted code, which lives in `reply`.
Re-running the audit with `loop.py`'s own `extract()` (`prov2.py`) matches 52 of 56
accepted bodies byte-for-byte, after whitespace normalisation, to a logged successful
generation, and the 4 unmatched are exactly the 4 declared supervisor-written bodies
(`p4_algebra`, `prod_expand_quad`, `prod_mp_sub6`, `bern_step`). The headline
attribution is confirmed by independent check rather than by the author's bookkeeping.

# Follow-up: uniqueness of the witness formalized (2026-12-19)

Acting on E1 beyond the wording fix, the uniqueness half of the identification has been
moved from prose into the kernel.

Two theorems were added to `LjunggrenBern.lean`, both written by the supervising model
and outside the generation cohort, so the cohort figures (52 of 56) are unchanged while
the file now holds 60 theorems:

- `ljunggren_p4_witness_unique` : given two integers t, t' each satisfying the conclusion
  of `ljunggren_p4_clean` for all pairs, p | t - t'. Proof: instantiate at (a,b) = (2,1),
  subtract the two divisibilities to get p^4 | p^3 * (4 * (t - t')), cancel p^3 by
  `mul_dvd_mul_iff_left`, then p prime and 5 <= p rule out p | 4.
- `ljunggren_p4_tau_unique` : existence together with uniqueness modulo p in one
  statement, obtained by composing the above with `ljunggren_p4_clean`.

Both PASS with axioms exactly [propext, Classical.choice, Quot.sound]; no `sorryAx`.
The first passed Lean on the first attempt.

Why this settles the substance of E1. The witness enters the conclusion only as t * p^3
under modulus p^4, so two integers congruent mod p satisfy exactly the same congruences:
uniqueness mod p is the strongest pinning the statement admits, and it is now
machine-checked. What remains informal is only the NAME - the expression of tau_p as
e_{p-3}(1,...,p-1)/p. Closing that would require bridging the development's
evaluation-based expansion to `Polynomial.coeff`, where Mathlib's
`Finset.prod_X_add_C_coeff` (Vieta.lean:70) supplies the symmetric function directly. We
have not written that bridge, and the paper says so.
