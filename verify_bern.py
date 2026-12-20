# Reduce "3*t = B_{p-3} mod p" to an integer-only statement.
# Q := P^2 * sum_{k=1}^{p-1} 1/k^2   (an integer),  P = (p-1)!
# Claims: (1) Q = A^2 - 2*B*P exactly, where A = e_{p-2}, B = e_{p-3}
#         (2) Glaisher, integer form: p^2 | 3*d*Q - 2*p*b*P^2, where B_{p-3} = b/d lowest terms
#         (3) target: p | 3*d*t - b, with t = B/p
import sympy as sp
x = sp.symbols('x')
res = {k: [0, 0] for k in ['Qint', 'Qid', 'glaisher', 'target']}
for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]:
    F = sp.Poly(sp.expand(sp.prod([x+k for k in range(1,p)])), x)
    P = sp.factorial(p-1)
    A = int(F.coeff_monomial(x)); B = int(F.coeff_monomial(x**2))
    t = B // p
    H2 = sum(sp.Rational(1, k**2) for k in range(1, p))
    Q = P**2 * H2
    res['Qint'][1] += 1; res['Qint'][0] += (sp.denom(Q) == 1)
    Q = int(Q)
    res['Qid'][1] += 1; res['Qid'][0] += (Q == A**2 - 2*B*P)
    Bern = sp.bernoulli(p-3)
    b, d = int(sp.numer(Bern)), int(sp.denom(Bern))
    res['glaisher'][1] += 1
    res['glaisher'][0] += (d % p != 0 and (3*d*Q - 2*p*b*P**2) % p**2 == 0)
    res['target'][1] += 1; res['target'][0] += ((3*d*t - b) % p == 0)
for k, (o, n) in res.items():
    print(f"{k:9s} {o}/{n} {'OK' if o == n else 'FAIL'}")
