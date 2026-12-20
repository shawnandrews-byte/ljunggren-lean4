"""mod p^4 refinement: two claims, checked exhaustively on a range.
C1 (integral, formalizable): p^4 | C(ap,bp)*(P + p^3*(G b + G c)) - C(a,b)*(P + p^3*G a)
C2 (Bernoulli form): C(ap,bp) = C(a,b)*(1 - (1/3)*a*b*(a-b)*p^3*B_(p-3)) mod p^4
where F(x) = prod_{k=1}^{p-1}(x+k) = P + A x + B x^2 + U x^3 + ..., s = A/p^2, t = B/p,
G(n) = sum_{j<n} (s j + t j^2 + U j^3).
"""
from math import comb, factorial, prod
from sympy import primerange, bernoulli, Poly, symbols, Rational, Integer
x = symbols('x')
f1 = f2 = 0; n1 = n2 = 0
for p in primerange(5, 50):
    P = factorial(p-1)
    co = Poly(prod(x + k for k in range(1, p)), x).all_coeffs()[::-1]
    s, t, U = co[1]//p**2, co[2]//p, co[3]
    assert co[1] % p**2 == 0 and co[2] % p == 0
    G = lambda n: sum(s*j + t*j*j + U*j**3 for j in range(n))
    Bn = bernoulli(p-3); Bm = (int(Bn.p) * pow(int(Bn.q), -1, p**4 if False else p)) % p
    for a in range(1, 9):
        for b in range(a+1):
            c = a-b
            n1 += 1
            if (comb(a*p, b*p)*(P + p**3*(G(b)+G(c))) - comb(a, b)*(P + p**3*G(a))) % p**4: f1 += 1
            # C2 as a congruence mod p^4 needs B_(p-3) as a p-adic integer: use rational arithmetic mod p^4
            den = int(Bn.q)
            if den % p:
                n2 += 1
                Bq = (int(Bn.p) * pow(den, -1, p**4)) % p**4
                rhs = comb(a, b) * (1 - Rational(1,3).p * 0) # placeholder
                val = (comb(a*p, b*p) - comb(a, b) * (1 - a*b*c*p**3*Bq*pow(3, -1, p**4))) % p**4
                if val: f2 += 1
print(f"C1 integral identity: {n1-f1}/{n1} cases hold (failures {f1})")
print(f"C2 Bernoulli form:    {n2-f2}/{n2} cases hold (failures {f2})")
