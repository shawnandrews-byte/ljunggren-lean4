"""Is the mod p^4 Ljunggren defect universal in (a,b)? defect := C(ap,bp) - C(a,b) over p^3, mod p."""
from math import comb
from sympy import primerange, bernoulli, Rational, Integer
print("p  K_p(from a=2,b=1)  -2/3*B_(p-3) mod p   universal?")
for p in primerange(5, 60):
    K = {}
    uni = True
    for a in range(1, 8):
        for b in range(0, a+1):
            c = a - b
            d = comb(a*p, b*p) - comb(a, b)
            assert d % p**3 == 0, (p, a, b)
            q = (d // p**3) % p
            # model: q = C(a,b) * a*b*c * K  mod p
            if a*b*c % p:
                k = (q * pow(comb(a, b) * a*b*c % p, -1, p)) % p if comb(a,b) % p else None
                if k is not None:
                    K.setdefault("k", k)
                    if k != K["k"]: uni = False
            elif q % p:
                uni = False   # abc == 0 mod p but defect nonzero
    B = bernoulli(p-3)
    num, den = Integer(B.p), Integer(B.q)
    Bm = int((int(num) * pow(int(den), -1, p)) % p)
    pred = int((-2 * int(Bm) * pow(3, -1, p)) % p)
    print(f"{p:3d} {K.get('k','-'):>6} {pred:>14} {'yes' if uni else 'NO':>12}")
