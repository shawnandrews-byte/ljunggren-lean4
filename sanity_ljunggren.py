"""Independent numeric check of every formalized statement (evidence: numeric)."""
from math import comb, factorial, prod
from sympy import primerange
bad = []
for p in primerange(5, 60):
    P = factorial(p-1)
    F = lambda x: prod(x + k for k in range(1, p))
    W = lambda n: prod(F(j*p) for j in range(n))
    for m in range(6):
        if (F(m*p) - P) % p**3: bad.append(("key", p, m))
    for n in range(5):
        if factorial(n*p) != p**n * factorial(n) * W(n): bad.append(("fact", p, n))
        if (W(n) - P**n) % p**3: bad.append(("Wcong", p, n))
    if (comb(2*p-1, p-1) - 1) % p**3: bad.append(("wolst", p))
    if (comb(2*p, p) - 2) % p**3: bad.append(("central", p))
    if factorial(p-1)**2 * 2 % p: pass
    for a in range(1, 8):
        if (comb(a*p, p) - a) % p**3: bad.append(("glaisher", p, a))
        for b in range(a+1):
            if (comb(a*p, b*p) - comb(a, b)) % p**3: bad.append(("ljunggren", p, a, b))
for p in (2, 3):
    print(f"Babbage at p={p}: C(2p-1,p-1)-1 = {comb(2*p-1,p-1)-1}, mod p^2 = {(comb(2*p-1,p-1)-1) % p**2}")
print("p=3 Ljunggren (2,1) mod 27:", (comb(6,3)-comb(2,1)) % 27)
print("counterexamples found:", bad if bad else "none (primes 5..59, a<=7)")
