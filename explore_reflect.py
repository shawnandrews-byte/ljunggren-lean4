# Does F(x) = prod_{k=1}^{p-1}(x+k) satisfy F(-p-x) = F(x) identically, and what
# does coefficient matching give for A = e_{p-2}, B = e_{p-3}, U = e_{p-4}?
import sympy as sp
x = sp.symbols('x')
primes = [5,7,11,13,17,19,23,29,31,37]
print("reflection identity F(-p-x) == F(x):")
for p in primes:
    F = sp.expand(sp.prod([x+k for k in range(1,p)]))
    G = sp.expand(F.subs(x, -p-x))
    print(f"  p={p:3d} {'ok' if sp.simplify(F-G)==0 else 'FAIL'}")

print("\ncoefficients: A=e_{p-2}=[x^1], B=e_{p-3}=[x^2], U=e_{p-4}=[x^3], c4=[x^4]")
print("claims: p^2|A (Wolstenholme), p|B, p|U, and 2A = 2Bp - 3U p^2 + 4 c4 p^3 - ...")
for p in primes:
    F = sp.Poly(sp.expand(sp.prod([x+k for k in range(1,p)])), x)
    c = [int(F.coeff_monomial(x**i)) for i in range(0, min(p, 8))]
    A, B, U = c[1], c[2], c[3]
    s, t = A//p**2, B//p
    # full reflection relation for the x^1 coefficient
    rel = 2*A - sum((-1)**i * i * c[i] * p**(i-1) for i in range(1, min(p,8))) - (-A)
    exact = 2*A - sum((-1)**i * i * int(F.coeff_monomial(x**i)) * p**(i-1) for i in range(1, p))
    print(f"  p={p:3d} A%p^2={A%p**2} B%p={B%p} U%p={U%p} "
          f"(s-t)%p={(s-t)%p} refl_exact={exact} "
          f"(s-t+3*U//p*0)%p chk={(s - t + 3*(U//p)*sp.Rational(1,2))%p if U%p==0 else 'n/a'}")
