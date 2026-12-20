"""Symbolic: factor G(a) - G(b) - G(c) with a = b + c  (evidence: symbolic)."""
from sympy import symbols, simplify, factor, expand, Symbol, Rational, summation, factor_list
b, c, s, t, U, j = symbols('b c s t U j', integer=True)
a = b + c
S1 = lambda n: summation(j, (j, 0, n-1))
S2 = lambda n: summation(j**2, (j, 0, n-1))
S3 = lambda n: summation(j**3, (j, 0, n-1))
for name, S in (("sum j", S1), ("sum j^2", S2), ("sum j^3", S3)):
    d = factor(expand(S(a) - S(b) - S(c)))
    print(f"{name:8} ->", d)
G = lambda n: s*S1(n) + t*S2(n) + U*S3(n)
D = factor(expand(G(a) - G(b) - G(c)))
print("\nG(a)-G(b)-G(c) =", D)
print("\ndivided by b*c:", simplify(expand(G(a)-G(b)-G(c))/(b*c)))
