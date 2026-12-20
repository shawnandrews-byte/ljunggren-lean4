"""Identify K_p: fit against Bernoulli B_(p-3) and against the expansion coefficients s,t,u."""
from math import comb, factorial, prod
from sympy import primerange, bernoulli, Poly, symbols, Integer
x = symbols('x')
print(f"{'p':>3} {'K':>4} {'B_(p-3) mod p':>13} {'K/B':>5} {'from s,t,u':>10}")
ratios = []
for p in primerange(5, 48):
    P = factorial(p-1)
    # K from a=2,b=1
    q = ((comb(2*p, p) - 2) // p**3) % p
    K = (q * pow(2 * 2 % p, -1, p)) % p          # q = C(2,1)*a*b*c*K = 2*2*K
    B = bernoulli(p-3); Bm = (int(B.p) * pow(int(B.q), -1, p)) % p
    r = (K * pow(Bm, -1, p)) % p if Bm else None
    # expansion coefficients of F(x) = prod_{k=1..p-1} (x+k)
    co = Poly(prod(x + k for k in range(1, p)), x).all_coeffs()[::-1]   # co[i] = coeff of x^i
    a1, b1, u1 = co[1], co[2], co[3]
    s = a1 // p**2; t = b1 // p
    # G(n) = sum_{j<n} (s j + t j^2 + u1 j^3); predicted K from the algebra, via a=2,b=c=1
    G = lambda n: sum(s*j + t*j*j + u1*j**3 for j in range(n))
    # defect identity: C(ap,bp)*(P + p^3(G b + G c)) = C(a,b)*(P + p^3 G a) mod p^4
    lhs = (comb(2*p, p) * (P + p**3*(G(1)+G(1))) - 2*(P + p**3*G(2))) % p**4
    pred_ok = lhs == 0
    ratios.append(r)
    print(f"{p:>3} {K:>4} {Bm:>13} {str(r):>5} {'identity ok' if pred_ok else 'IDENTITY FAILS':>10}")
print("K/B constant across p?", "yes: " + str(set(ratios)) if len(set(ratios)) == 1 else f"no, varies: {ratios}")
