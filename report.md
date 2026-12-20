# A Bernoulli-free refinement of Ljunggren's congruence modulo p^4, in Lean 4
claim: (MAIN) for every prime p >= 5 and all a >= b >= 0, C(ap,bp) = C(a,b)*(1 - t_p*a*b*(a-b)*p^3) mod p^4, where t_p = e_(p-3)(1..p-1)/p is an explicit integer - the universal ab(a-b) shape, stated and proved without Bernoulli numbers. (SUPPORTING, not novel - formalized independently on 2026-11-22 in github.com/rabidlorax/math, see novelty_check.md) p^3 | C(ap,bp) - C(a,b); corollaries C(ap,p) = a, C(2p,p) = 2, C(2p-1,p-1) = 1 mod p^3, Babbage mod p^2 for p >= 3, p^2 | num(H_(p-1)). (2) mod p^4 refinement, Bernoulli-free: p^4 | C(ap,bp)*(P + p^3*(G b + G (a-b))) - C(a,b)*(P + p^3*G a), where P = (p-1)! and G n = sum_{j<n} (s j + t j^2 + U j^3) for the expansion constants of F.
evidence: formal (Lean PASS on LjunggrenBern.lean, 1067 lines, 58 theorems, no sorry; every theorem's axioms are exactly propext, Classical.choice, Quot.sound; Ljunggren.lean is the mod p^3 subset, 490 lines) + numeric cross-check (sanity_ljunggren.py: primes 5..59, a <= 7, no counterexample)
method: F(x) = prod_{k=1}^{p-1}(x+k) = (p-1)! + a x + b x^2 + c x^3. p^2 | a is Wolstenholme harmonic; p | b from F(-p) = F(0). Key lemma F(mp) = (p-1)! mod p^3 for all m. With (np)! = p^n n! W(n), W(n) = prod_{j<n} F(jp), cancellation gives the exact identity C(ap,bp) W(b)W(a-b) = C(a,b) W(a); reduce mod p^3 using W(n) = (p-1)!^n and cancel the unit (p-1)!^a. No Bernoulli numbers, no Kummer, no Jacobsthal.
result: 56 of 56 lemmas proved (52 bodies by Qwen, 4 by Claude after Qwen exhausted its rounds: p4_algebra, prod_expand_quad, prod_mp_sub6, bern_step); 269 logged Qwen attempts; the 16 lemmas of the ab(a-b) chain all passed, 14 of them on the first attempt, in 17 minutes total; hint ablation over 3 independent repetitions per condition at a matched 4-round cap: with hints 20, 20, 22 of 29 (mean 20.7; 24 proved at least once, 16 in every repetition), without hints 4, 6, 8 of 29 (mean 6.0; union 10, always 3). Model generation time 18.2 h development + 13.5 h ablation, no API cost.
novelty: Ljunggren's congruence (1952) appears not to have been formalized before. Prior Lean 4 work (arXiv:2604.16507 / ARGO-LABORATORY; JoseClaudioSJr/wolstenholme-lean) covers only C(2p,p) = 2 and C(2p-1,p-1) = 1 mod p^3; the congruence is not in Mathlib (checked by name and text). Bounded claim: public search plus those two repos, not an exhaustive sweep of Lean repositories.
author: Shawn Andrews (sole author, models as instruments). Authorship: author directs; Claude Opus wrote the proof route, all 58 statements, every hint, the driver, the two base lemmas and 4 proof bodies (p4_algebra, prod_expand_quad, prod_mp_sub6, bern_step); Qwen4-35B-A3B (UD-IQ3_XXS, local, KoboldCpp) wrote the other 52 accepted proof bodies.
limits: classical theorem, no new mathematics. Ablation: 3 repetitions per condition bound sampling noise, but one model, one hint set, one decomposition - not a benchmark. Attempt counts for the 9 harmonic-stage lemmas aggregate attempts made under earlier, weaker hints.
scripts: Ljunggren.lean, base.lean, lemmas.json, loop.py, loop_ablate.py, assemble.py, fill_numbers.py, stats.py, sanity_ljunggren.py, proofs/, transcript.jsonl, transcript_ablate.jsonl, paper/main.tex (+ main.pdf), artifact/ (release-ready copy with README)
reproduce: ml.sh lean LjunggrenP4.lean ; python assemble.py && ml.sh lean Ljunggren.lean ; ml.sh py sanity_ljunggren.py ; python fill_numbers.py
earlier stage reports: report_harmonic.md (harmonic form only)

open (numeric only, NOT proved): the Bernoulli form C(ap,bp) = C(a,b)(1 - (1/3) a b (a-b) p^3 B_(p-3)) mod p^4, and the two congruences p | e_(p-4), e_(p-2)/p^2 = e_(p-3)/p mod p that give the universal a*b*(a-b) shape. See research_notes_p4.md.

## mod p^4 universal shape (added 2026-12-19)
route: reflection symmetry F(-p-x) = F(x) (reindex k -> p-k, p-1 even). Three point
evaluations give p^3 | A - Bp + Up^2 and p^3 | 3(A - Bp + 3Up^2); their difference is
p | 6U, hence p | U (p >= 5), hence p^3 | p^2(s-t), hence s = t mod p. Then the exact
identity 12*(G a - G b - G c - t*ab(a-b)) = 12bc(s-t) + 3U*Delta and coprimality of p
with 12 give p | G a - G b - G c - t*ab(a-b); combined with eq (p4), with the p^3
congruence, and with Wilson to invert (p-1)! = -1, this yields ljunggren_p4_clean.
evidence: formal (PASS, axioms propext/Classical.choice/Quot.sound on u_dvd, st_dvd,
G_diff_dvd, shape_algebra, ljunggren_p4_shape, ljunggren_p4_clean) + numeric
(verify_shape.py: reflection identity exact for p <= 37; m0, m1, p|U, s=t for p <= 47;
the 12-identity, the pre-division shape and the clean form each 455/455 cases)
open: 3*t_p = B_(p-3) mod p holds for 5 <= p <= 59 but needs Voronoi machinery Mathlib
lacks - stated as conjecture, numeric only.
scripts: explore_reflect.py, explore_reflect2.py, verify_shape.py, gen_shape.py,
assemble_shape.py; novelty_check.md records the prior-art search.

## Bernoulli identification reduced to one classical input (2026-12-19)
claim: the conjecture 3*t_p = B_(p-3) mod p is now exactly as strong as Glaisher's
congruence sum_{k=1}^{p-1} 1/k^2 = (2/3)*p*B_(p-3) mod p^2, and nothing more.
route: Q := P^2*sum 1/k^2 is an integer and Q = A^2 - 2*B*P = p^4*s^2 - 2*p*t*P exactly
(from P*H = A and 2*B = P*(H^2 - sum 1/k^2)). Glaisher in integer form is
p^2 | 3*delta*Q - 2*p*beta*P^2 with B_(p-3) = beta/delta, p not dividing delta.
Substituting and cancelling one p gives 2*P*(3*delta*t + beta*P) = 0 mod p; p does not
divide 2 or P, and Wilson gives P = -1, so p | 3*delta*t - beta.
evidence: formal, conditional (ljunggren_p4_bernoulli takes the integer Glaisher
congruence as a hypothesis and concludes both p | 3*delta*t - beta and the main shape;
PASS, axioms propext/Classical.choice/Quot.sound, no sorryAx) + numeric
(verify_bern.py: Q integral, Q = A^2 - 2BP, Glaisher, and the target, 15/15 primes
5..59; verify_faulhaber.py: sum_{k<p} k^(p-3) = p*B_(p-3) mod p^2, 15/15)
limits: Glaisher itself is NOT proved. Mathlib has von Staudt-Clausen, Faulhaber and
padicValRat_bernoulli but no Kummer congruence, which the standard proof needs
(B_m/m = B_(p-3)/(p-3) mod p for m = p^2-p-2). So the Bernoulli form of the main
theorem remains conditional on one named classical congruence.
scripts: verify_bern.py, verify_faulhaber.py, gen_bern.py, assemble_bern.py
