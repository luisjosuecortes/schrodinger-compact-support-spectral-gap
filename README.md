# The cubic spectral gap for one-dimensional Schrödinger operators with compactly supported nonnegative potentials

**Luis Josué Cortés Anzurez**

[Paper (PDF)](paper/main.pdf) · [Lean proof](lean/) · [Proof correspondence](lean/CORRESPONDENCE.md) · [Verification](verification/README.md)

## Main result

For every fixed real potential $V\in L^\infty(\mathbb R)$ which is
nonnegative almost everywhere, nonzero as an $L^\infty$ element, and
essentially compactly supported, let $\lambda_0(L)<\lambda_1(L)$ be
the lowest two Dirichlet eigenvalues on $(-L/2,L/2)$.
Take a fixed symmetric enclosure $[-R,R]$ of the essential support.
Let $A_0,B_0,C_0,D_0$ be the entries of its physical zero-energy
transfer matrix. Then $C_0>0$ and

$$
\lambda_1(L)-\lambda_0(L)=\frac{K_V}{L^3}+O_V(L^{-4}),
\qquad
K_V=16\pi^2\frac{\sqrt{(A_0-D_0)^2+4}}{C_0}>0.
$$

The coefficient is independent of the chosen symmetric enclosure.
In particular, the gap has positive two-sided bounds of order $L^{-3}$.
The result establishes the nonnegative, compact-support assertion
in Remark 10 of [Kerner and Täufer (2024)](https://doi.org/10.1007/s00013-024-02060-3),
with an exact leading coefficient and quantitative remainder.
No symmetry or continuity of the potential is assumed.
The sign-changing extension and noncompact-support problems are not
claimed.

## Exact formal scope

The Lean theorem
`CampaignII.spectral_physical_cubic_gap`
proves the entire quantitative gap result for actual real functions
satisfying the physical integral Schrödinger equations

$$
u(y)-u(x)=\int_x^y p(t)\,dt,\qquad
p(y)-p(x)=-E\int_x^y u(t)\,dt+\int_x^y u(t)\,dQ(t),
$$

on every closed subinterval, where $Q$ is a globally monotone
Lipschitz primitive with constant exterior tails and positive rise.
Here the second integral identity is formally a combined all-tag
Riemann–Stieltjes limit. The theorem constructs two positive
energies, proves the exact classification of all earlier real
energies, and gives a fixed explicit-order remainder and two-sided
cubic bounds. The separate theorem
`spectral_physical_left_dirichlet_proportional`
certifies simplicity in the real solution space.

The conventional paper proves the correspondence with the standard
complex $L^2$ Dirichlet operator, of domain $H^2\cap H^1_0$, including
bounded measurable potentials and the identification of the
constructed first oscillator zero with $\pi$. These operator-domain,
Lebesgue/Sobolev, complex spectral and named-$\pi$ identifications
are **not separately formalized in Lean**. The integral theorem is
unconditional in its stated framework; no existence, matrix, root,
or gap assumption is left as an obligation. See
[the exact scope and proof map](lean/CORRESPONDENCE.md).

## Reproduction

The formal project contains 49 local source modules, preserved
byte-for-byte from the verified development. It uses Lean 4.19.0 and
Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
After installing the pinned dependencies as described in
[lean/README.md](lean/README.md), run:

```sh
cd lean
lake clean campaign_ii
lake build
lake env lean -j 1 Audit.lean
```

From the repository root, the integrity verifier checks the frozen
source closure and every listed artifact:

```sh
python3 verification/verify_integrity.py
```

## Contents

| Directory | Contents |
|---|---|
| [paper/](paper/) | PDF, LaTeX sources, references and detailed supplementary proofs |
| [lean/](lean/) | Complete local proof closure, audit and pinned toolchain |
| [verification/](verification/) | Successful checks, source/object fingerprints and internal reviews |

The recorded checks used existing pinned compiled dependencies.
A fresh standalone clean build is a reproduction procedure, not a
claim that it was executed on the storage-constrained host.
No downloaded dependencies or compiled Lean objects are bundled.
The mathematical proof is not based on numerical experiments.
The proof arguments have undergone independent internal review, not
external refereeing. No exhaustive literature priority is claimed.

## Citation

Luis Josué Cortés Anzurez, *The cubic spectral gap for one-dimensional
Schrödinger operators with compactly supported nonnegative potentials*.
See [CITATION.cff](CITATION.cff).
Author profile: [luisjosuecortes](https://github.com/luisjosuecortes).

The packaged root and audit were also checked successfully against the
byte-matched pinned objects (23 standard-axiom reports).
