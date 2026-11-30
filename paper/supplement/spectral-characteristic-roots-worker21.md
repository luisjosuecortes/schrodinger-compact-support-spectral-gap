# Exact two characteristic roots and leading energy-gap coefficient

Corte 12, worker 21. This is the generic characteristic-root synthesis
for the positive determinant-one transfer band. It uses the actual
normalized unit oscillator and the previously checked characteristic/phase
equivalence, not assumed sine and cosine functions.

## Statement

Let A,B,C,D be real functions of energy, defined at least on [0,e0],
where e0>0. Suppose H,c>0 and J>=0, and for every E in this band,

    B(E)>0, c<=C(E)<=H, A(E)+D(E)>0,
    |A(E)|, |D(E)|<=H,
    A(E)D(E)-B(E)C(E)=1.

Assume A,C,D are each J-Lipschitz on this band. No separate
Lipschitz assumption on B is needed.

There exist actual functions co,si on [0,8] with co(0)=1, si(0)=0
and all-tag increment equations co'=-si, si'=co, and a first positive
zero beta of si with 2<=beta<=6. In particular si(beta)=0 and
si(x)>0 for 0<x<beta.

There are constants d0,K>0 and R1,R2>=0, independent of d, such that
for every d>=d0 there are exactly two characteristic roots in
0<k<=beta/d, with

    0<k1<k2<beta/d,
    |d^3(k2^2-k1^2)-K| <= R1/d+R2/d^2.

Here the characteristic is the literal expression
spectralCharacteristic A B C D co si d k, and its zero is equivalent
to k=k1 or k=k2 throughout the specified positive frequency interval.
The leading coefficient is exactly

    K = 2 beta^2 R(A(0),D(0))/C(0),

where R(A,D)=spectralDiscriminantRoot A D is the already constructed
nonnegative root of R^2=(A-D)^2+4.

## Construction and proof

Construct the normalized unit oscillator using spectral_oscillator_exists.
The first-half theorem gives alpha, beta, the two zero identities,
and all required first and second quadrant signs. Construct the actual
normalized primitive phi of 1/(1+x^2) on [-1,1] using
spectral_arctan_on_unit_exists. These choices are independent of d.

Apply spectral_impedance_family to obtain ordered branches z1<z2<0
on [0,e0]. Set

    Z = 2H/c,
    Lz = (1+H+Z)J/c,
    delta = 2/H.

Both branches are bounded below by -Z, are Lz-Lipschitz, and their
separation is at least delta. Their union exhausts the real roots of

    C(E) z^2+(A(E)+D(E))z+B(E)=0.

Choose the fixed constants

    d0 = 1+beta+beta^2/e0+8Z beta+2(Z+2Lz),
    K = 2 beta^2 (z2(0)-z1(0)),
    R1 = 6 Z^2 beta^2,
    R2 = 4(Lz+Z^3) beta^4.

The first three positive hypotheses ensure Z>0, Lz>=0, delta>0,
and the branch order ensures K>0. At zero energy, both z1 and z2
are roots of the same quadratic as the explicit low/high impedance
branches. The four possible assignments are checked against the strict
order: identical assignments and reversed order are impossible.
Thus the ordered branches agree, and the already checked
spectral_impedance_roots separation identity gives

    C(0)(z2(0)-z1(0)) = spectralDiscriminantRoot (A(0)) (D(0)).

Division is legitimate since C(0)>=c>0. This proves the stated exact
formula for K, not merely positivity or comparability.

Now fix any d>=d0 and put u=beta/d. The chosen threshold ensures

    d>=1, 0<u<=1, u^2<=e0,
    Z u<=1/8, 2(Z+2Lz u^2)<d, d u=beta.

For the energy-band inequality, d>=beta^2/e0 implies beta^2<=e0 d,
and d>=1 gives e0 d<=e0 d^2. All divisions have positive denominator.
The other inequalities follow directly from the respective nonnegative
summands of d0. The impedance branch bounds, separation and Lipschitz
estimates therefore hold on [0,u^2].

Apply spectral_quantization_two_roots with a=d, M=Z, J=Lz and
delta=2/H. This supplies ordered roots u/2<k1<k2<u of the two
phase residuals and excludes any additional residual zero on [0,u].
For every positive k<=u, k^2<=e0; consequently the positive transfer
hypotheses and exact branch quadratic hold there. The theorem
spectral_characteristic_phase_iff converts the disjunction of phase
residual zeros into the literal characteristic zero. Composition of
these two equivalences proves exact root exhaustion on 0<k<=u.

Finally spectral_quantization_gap_fixed_phase gives

    |d^3(k2^2-k1^2)-2 beta^2(z2(0)-z1(0))|
        <= 6 Z^2 beta^2/d+4(Lz+Z^3)beta^4/d^2,

which is precisely the remainder above. No limit theorem or
asymptotic notation is needed to obtain the explicit estimate.

## Verification and exact scope

New module: CampaignII/SpectralCharacteristicRoots.lean.
New public theorem: CampaignII.spectral_characteristic_two_roots.
Its sole import is the already compiled SpectralCharacteristicPhase.
The outer existential includes the normalized oscillator equations,
beta bounds and the first-positive-zero assertion. Every constant is
chosen before the universal quantifier over d.

Final successful run: CPU2, -j1, timeout75; exit0; 33.19 seconds;
peak RSS 1284244 KiB. The sole axiom report is exactly
[propext, Classical.choice, Quot.sound]. Initial attempt had an
indentation/parser issue; second exhausted the default heartbeat
budget. Both were corrected in the third attempt, which also exposes
the first-zero assertion requested by prime.

Successful retained files:
- formalizacion/verificacion/corte12/spectral-characteristic-roots-worker21-03.log
- formalizacion/verificacion/corte12/spectral-characteristic-roots-worker21-03.exit

SHA-256:
- source: abe69f5b58d9d76f2f276d73965884d6ddeaedc1093f45a4b61c58db69ecf676
- compiled object: 668ea1416f68baaa04e68ba7c8b3b8c8d398babbbfe1a35f99397209fd4c9fbe

Each compilation passed the available-memory and disk-space guards.
Final available disk was 936276 KiB. No older module was rebuilt,
no root import was edited, and no uncached or trigonometric import
was introduced.

This theorem concerns the exact scalar characteristic of the supplied
positive transfer band. The identification of the characteristic with
the actual gauge shooting problem, and any subsequent operator-domain
or eigenvalue-indexing claims, are separate obligations owned by the
coordinator. The theorem does not exclude roots outside the displayed
frequency interval, nor assert anything about negative energies.
