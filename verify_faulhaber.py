# Claim asserted in research_notes_p4.md: sum_{k=0}^{p-1} k^(p-3) = p*B_(p-3) mod p^2,
# in the p-integral sense (multiply by the denominator of B_(p-3), which is prime to p).
import sympy as sp
ok = n = 0
for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]:
    S = sum(k**(p-3) for k in range(1, p))
    B = sp.bernoulli(p-3)
    b, d = int(sp.numer(B)), int(sp.denom(B))
    n += 1
    ok += (d % p != 0 and (d*S - p*b) % p**2 == 0)
print(f"faulhaber {ok}/{n} {'OK' if ok == n else 'FAIL'}")
