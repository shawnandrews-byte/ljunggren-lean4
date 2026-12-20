# Full chain from the two reflection relations to the universal ab(a-b) shape.
import sympy as sp
x = sp.symbols('x')
primes = [5,7,11,13,17,19,23,29,31,37,41,43,47]
ok = {k: 0 for k in ['m0','m1','pU','st','id12','shape','clean']}
tot = {k: 0 for k in ok}
for p in primes:
    F = sp.Poly(sp.expand(sp.prod([x+k for k in range(1,p)])), x)
    P = sp.factorial(p-1)
    A = int(F.coeff_monomial(x)); B = int(F.coeff_monomial(x**2)); U = int(F.coeff_monomial(x**3))
    # relation from x = -p  (i.e. F(-p) = F(0))
    tot['m0'] += 1; ok['m0'] += ((A - B*p + U*p**2) % p**3 == 0)
    # relation from x = p vs x = -2p  (F(-2p) = F(p))
    tot['m1'] += 1; ok['m1'] += ((3*(A - B*p + 3*U*p**2)) % p**3 == 0)
    tot['pU'] += 1; ok['pU'] += (U % p == 0)
    s, t, u = A//p**2, B//p, U//p
    tot['st'] += 1; ok['st'] += ((s - t) % p == 0)
    G = lambda n: sum(s*j + t*j**2 + U*j**3 for j in range(n))
    for a in range(1, 8):
        for b in range(0, a+1):
            c = a - b
            # exact integer identity: 12*(G a - G b - G c - t*a*b*c) = 12*b*c*(s-t) + U*E3
            E3 = 3*((a*(a-1))**2 - (b*(b-1))**2 - (c*(c-1))**2)
            lhs = 12*(G(a) - G(b) - G(c) - t*a*b*c)
            tot['id12'] += 1; ok['id12'] += (lhs == 12*b*c*(s-t) + U*E3)
            # universal shape, pre-division:  p^4 | (X-Y)*P - p^3*Y*t*a*b*(a-b)
            X = sp.binomial(a*p, b*p); Y = sp.binomial(a, b)
            tot['shape'] += 1
            ok['shape'] += (int((X - Y)*P - p**3*Y*t*a*b*c) % p**4 == 0)
            # clean form: C(ap,bp) = C(a,b)*(1 - p^3*t*a*b*(a-b))  mod p^4
            tot['clean'] += 1
            ok['clean'] += (int(X - Y*(1 - p**3*t*a*b*c)) % p**4 == 0)
for k in ['m0','m1','pU','st','id12','shape','clean']:
    print(f"{k:6s} {ok[k]}/{tot[k]} {'OK' if ok[k]==tot[k] else 'FAIL'}")
