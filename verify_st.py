"""s = e_(p-2)/p^2, t = e_(p-3)/p, U = e_(p-4): check p|U, s = t mod p, K_p = -t mod p."""
from math import factorial, prod, comb
from sympy import primerange, Poly, symbols, bernoulli
x = symbols('x')
print(f"{'p':>3} {'p|U':>4} {'s-t mod p':>9} {'K_p+t mod p':>11} {'3*e_(p-3)/p - B_(p-3) mod p':>26}")
for p in primerange(5, 60):
    co = Poly(prod(x + k for k in range(1, p)), x).all_coeffs()[::-1]
    s, t, U = int(co[1])//p**2, int(co[2])//p, int(co[3])
    K = ((comb(2*p, p) - 2)//p**3 * pow(4 % p, -1, p)) % p
    Bn = bernoulli(p-3); Bm = (int(Bn.p)*pow(int(Bn.q), -1, p)) % p
    print(f"{p:>3} {str(U % p == 0):>4} {(s-t) % p:>9} {(K+t) % p:>11} {(3*t - Bm) % p:>26}")
