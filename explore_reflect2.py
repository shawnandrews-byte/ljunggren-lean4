# Exact consequence of F(-p-x)=F(x) on the x^1 coefficient:
#   2*c1 = sum_{i>=2} (-1)^i * i * c_i * p^(i-1)
# and its mod-p^3 truncation: 2A = 2Bp - 3U p^2 mod p^3, so with A=p^2 s, B=p t, p|U:
#   s = t - (3/2)(U/p)*p ... -> s == t mod p
import sympy as sp
x = sp.symbols('x')
for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]:
    F = sp.Poly(sp.expand(sp.prod([x+k for k in range(1,p)])), x)
    c = [int(F.coeff_monomial(x**i)) for i in range(p)]
    lhs = 2*c[1]
    rhs = sum((-1)**i * i * c[i] * p**(i-1) for i in range(2, p))
    A, B, U = c[1], c[2], c[3]
    s, t = A//p**2, B//p
    trunc = (2*A - 2*B*p + 3*U*p**2) % p**3
    print(f"p={p:3d} exact_refl={'ok' if lhs==rhs else 'FAIL'} "
          f"p2|A={A%p**2==0} p|B={B%p==0} p|U={U%p==0} "
          f"trunc_2A-2Bp+3Up^2 mod p^3={trunc} (s-t)%p={(s-t)%p}")
