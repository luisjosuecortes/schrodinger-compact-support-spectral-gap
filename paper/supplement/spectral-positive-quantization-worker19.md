# Real low-energy quantization: existence, order, and an explicit gap remainder

This note supplies the continuous scalar root step needed in Sections 5--6 of
`general-potential-spectral-gap.md`. All functions, roots and inequalities
below are actual real objects. The proof does not use numerical sampling of
the characteristic equation, an assumed root, or an imported trigonometric
or topology library.

## 1. Intermediate value and the arctangent primitive

Let f be uniformly continuous on a real interval [l,r], l<=r, with
f(l)<=0<=f(r). Bisect the current interval at its midpoint, retaining
the half whose lower endpoint has nonpositive f-value and whose upper
endpoint has nonnegative f-value. The resulting nested closed intervals
[l_n,r_n] have width (r-l)/2^n. Since 2^n>=n+1 and the real Archimedean
bound holds, their widths tend to zero. The sequence of lower endpoints
is Cauchy: all endpoints at indices at least N lie in [l_N,r_N].
The previously certified real Cauchy completeness theorem gives a real
limit x. It lies in every nested interval, because an exterior limit
would have positive distance from all sufficiently late lower endpoints.
Uniform continuity and the endpoint signs now imply f(x)=0. Indeed if
f(x)>0 the lower endpoint sufficiently near x must have positive value;
if f(x)<0 the upper endpoint sufficiently near x must have negative
value. This proves `spectral_uniform_ivt_zero`. An ordered absolute
secant bound |f(y)-f(x)|<=K(y-x) with K>=0 implies uniform continuity
by choosing delta=epsilon/(K+1); that theorem is
`spectral_secant_uniform_continuous`.

On [-1,1], let g(x)=1/(1+x^2). Direct subtraction of fractions gives

    |g(y)-g(x)| = |(x-y)(x+y)|/((1+x²)(1+y²)) <= 2|y-x|.

Thus g is uniformly continuous. The actual primitive existence theorem
in SpectralPrimitiveExistence gives a real primitive, which can be
normalized by subtraction of its value at zero. Write phi for this
normalized primitive. In the uniform all-tag increment framework it
satisfies phi(0)=0 and increment coefficient g. By the tagged Riemann
FTC, and 1/2<=g<=1 on [-1,1],

    (y-x)/2 <= phi(y)-phi(x) <= y-x   (-1<=x<=y<=1).

The same estimate in both orders gives the absolute 1-Lipschitz bound.
For any x in [-1,1], the coefficient of phi-id is
g(z)-1=-z²/(1+z²). Between 0 and x its absolute value is at most x².
The endpoint bound applied to this primitive gives

    |phi(x)-x| <= |x|³.

This is the actual normalized principal arctangent restricted to the
unit interval, in the sense of its normalized derivative equation.
Equality to a separately named Mathlib trigonometric function is not
part of the formal result. No Taylor theorem or limit premise is used.

## 2. Exact existence and uniqueness of two branch roots

Let a>0 be the length of each free tail, p>0 the fixed first positive
half-period of the unit oscillator, and u=p/a. The Lean theorem works
directly with a,u and the product a*u, so p need not be introduced as
an additional parameter. Let z_1,z_2 be two real energy-dependent
impedances on [0,u²]. Assume there are real constants M,J>=0 and
delta>0 such that, for both branches,

    -M <= z_i(E) < 0;
    |z_i(F)-z_i(E)| <= J(F-E)   (0<=E<=F<=u²);
    delta <= z_2(E)-z_1(E)      (0<=E<=u²).

These are explicit bounds on actual transfer-root functions, not
assumptions that the eventual eigenvalue roots already exist.
Assume also

    M*u <= 1,
    2H < a,   H=M+2J*u².

These conditions hold for sufficiently large a if p,M,J are fixed.
Set

    f_i(k)=a(k-u)-phi(k*z_i(k²))   (0<=k<=u).

The phase argument belongs to [-1,0]. For 0<=x<=y<=u, expanding the
argument difference gives

    |y*z_i(y²)-x*z_i(x²)|
      <= (y-x)M + xJ(y²-x²)
      <= H(y-x).

The arctangent secant bound then gives

    (a-H)(y-x) <= f_i(y)-f_i(x) <= (a+H)(y-x).

In particular f_i is uniformly continuous and strictly increasing.
At k=u/2 the absolute phase term is at most M*u/2, whereas
a(k-u)=-a*u/2; since a>M, the value of f_i is strictly negative.
At k=u its phase argument is strictly negative, so phi of that
argument is negative and f_i(u)>0. The IVT above supplies a real
root k_i in (u/2,u), and strict increase makes it the unique root
of that branch in the whole closed interval [0,u].

At k_1, put T=phi(k_1*z_2(k_1²))-phi(k_1*z_1(k_1²)).
The arctangent secant inequalities give

    delta*k_1/2 <= T <= 2M*k_1.

In particular f_2(k_1)=-T<0. The unique zero of f_2 lies strictly
to its right, so k_1<k_2. This proves that there are exactly two
roots of the disjunction of branch equations on [0,u], with the
specified strict order. This is stronger than a conditional sign
or root-comparison calculation: the real roots have been constructed
by existence theorems within the formal development.

## 3. Finite two-sided energy separation

The secant bounds for f_2 between the two roots give

    (a-H)(k_2-k_1) <= T <= (a+H)(k_2-k_1).

From a>2H, k_1>u/2 and k_2<u we obtain the convenient explicit
inequalities

    delta*u/8 <= a*(k_2-k_1) <= 4M*u.

Both roots are in (u/2,u), hence u<k_2+k_1<2u. Multiplication by the
positive sum and then by a² gives

    delta*(a*u)²/8 <= a³*(k_2²-k_1²) <= 8M*(a*u)².

For fixed p=a*u this bounds the positive energy separation above
and below by positive multiples of a^(-3). There is no assumption
that the two branches have parallel slopes or a constant impedance.

## 4. Quantitative leading coefficient

For either root k, let z0=z_i(0) and write e=a(k-u)-z0*k.
The phase equation, its cubic error, and the energy Lipschitz
bound imply

    |a(k-u)| <= M*u,
    |e| <= (J+M³)*u³.

Multiplying the latter approximation by a and isolating the
constant zero-energy shift gives

    a²(k-u)-a*u*z0 = z0*a(k-u)+a*e,
    |a²(k-u)-a*u*z0| <= M²*u+a*(J+M³)*u³.

The exact difference-of-squares identity is

    a³(k²-u²)-2(a*u)²*z0
      = (a*k+a*u)*(a²(k-u)-a*u*z0)
        +(a*u*z0)*a(k-u).

Taking absolute values, using 0<=k<=u and |z0|<=M, bounds the
right side by

    3*a*M²*u² + 2*a²*(J+M³)*u⁴.

Subtract the two such expressions. The triangle inequality yields
the finite error estimate

    |a³(k_2²-k_1²)-2(a*u)²*(z_2(0)-z_1(0))|
        <= 6*a*M²*u²+4*a²*(J+M³)*u⁴.

Substitute u=p/a, using a>0. The certified fixed-phase theorem is

    |a³(k_2²-k_1²)-2p²*(z_2(0)-z_1(0))|
        <= 6M²p²/a + 4(J+M³)p⁴/a².

This is an explicit finite statement, including the leading
coefficient. For a fixed positive p and fixed M,J it directly
implies the conventional asymptotic energy gap
2p²(z_2(0)-z_1(0))/a³+O(a^(-4)).
With a=(L-2R)/2 for fixed R, the coefficient in L is
16p²(z_2(0)-z_1(0)). The last asymptotic conversion is prose, not
a separate Lean limit declaration in these four modules.

## 5. Literal transfer interpretation and remaining bridge

For a positive determinant-one transfer with entries A,B,C,D,
the characteristic polynomial of the impedance is
C z²+(A+D)z+B. Its discriminant is (A-D)²+4. The coordinator's
separate impedance-family theorem derives actual negative branches,
their uniform size and separation, and Lipschitz bounds from
positive transfer entries. Our theorem accepts exactly those
explicit branch bounds. The positive zero-energy separation is
sqrt((A(0)-D(0))²+4)/C(0).

The actual piecewise/global Dirichlet characterization is the
separate theorem in SpectralFundamentalTransfer/SpectralGlobalTransfer:
with normalized free basis entries c and s/k, the characteristic is

    B*c² + C*(s/k)² + (A+D)*(s/k)*c.

At a nonzero c it vanishes iff z=s/(k*c) is an impedance root.
Worker21's actual unit oscillator has first quarter and half
endpoints alpha,beta, where s(beta)=0,c(beta)=-1; his local phase
theorem proves phi(s(theta)/c(theta))=theta-beta when
|theta-beta|<=1/2. Taking p=beta and strengthening M*u<=1/4
ensures both scalar roots lie inside this chart. Injectivity of
phi there identifies the ratios exactly.

For completeness of the positive characteristic root window,
the first-half oscillator signs imply no characteristic zero with
c>=0, since B,C,A+D>0, k>0, s>=0, and c²+s²=1. At beta,
s=0,c=-1 also excludes a zero. In the negative-cosine region
alpha<theta<beta, s>0, c<0. If a characteristic zero occurs,
|s/c|<=M*u<=1/4. On [alpha,beta], s and c are nonincreasing by
their actual derivative signs. For theta<=beta-1/2 this gives
s(theta)/(-c(theta)) >= s(beta-1/2)/(-c(beta-1/2))>=1/2,
where the last inequality is the ratio secant bound at beta.
This contradicts the small ratio. Thus no earlier positive root
is missed by the local phase chart. Once the phase/characteristic
integration is certified, the two roots are the two lowest positive
Dirichlet shooting energies, without needing min--max bracketing.
Exclusion of nonpositive energies uses the separate nonnegative
potential energy identity. Identifying these shooting solutions
with a particular self-adjoint operator's domain and spectrum,
and proving the theorem for arbitrary merely L-infinity potentials,
are additional analytic obligations; this note does not claim that
the four modules by themselves establish them.

## 6. Formal scope and recorded validation

Four new modules, in order:

| Module | Main public conclusions |
|---|---|
| SpectralRootIVT | spectral_uniform_ivt_zero; spectral_secant_uniform_continuous |
| SpectralArctanPrimitive | actual normalized primitive existence, secant and cubic bounds |
| SpectralPositiveQuantization | argument/residual secants, unique root, exact ordered two-root and finite gap theorem |
| SpectralQuantizationRemainder | root error, energy error, two-branch error, fixed-phase leading coefficient |

The final compile records are under formalizacion/verificacion/corte12,
with names spectral-root-ivt-worker19-02, spectral-arctan-primitive-worker19-02,
spectral-positive-quantization-worker19-02, and
spectral-quantization-remainder-worker19-02 (.log and .exit).
After the coordinator assigned CPU4, each new module was checked
with cached imports, one Lean thread, 75-second timeout, available
memory at least 2 GiB and disk free at least 180 MiB. Successful
sessions were 99945, 41620, 71673 and 90385, respectively; all
exited 0. Fourteen printed public axiom reports use exactly
propext, Classical.choice and Quot.sound. No final source contains
proof placeholders, unchecked native computation or added axioms.
The initial failed attempts are retained; errors were corrected
in the new modules only. No historical module or root was rebuilt.

The checksum inventory is
`formalizacion/verificacion/corte12/spectral-quantization-worker19.sha256`.
This is an author verification report, not independent review.
