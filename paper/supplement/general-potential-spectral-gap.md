# The large-interval spectral gap for a fixed nonnegative compactly supported potential

**Date:** 28 November 2026.

**Status:** Complete conventional proof candidate for the nonnegative compact-support assertion in Remark 10 of Kerner–Täufer (2024), including a strictly positive leading coefficient and an error of order \(L^{-4}\). Independent mathematical review remains necessary. No Lean formalization, build, or axiom audit is claimed. No external priority claim is made.

## 1. Theorem

Let \(v\in L^\infty(\mathbb R;\mathbb R)\) be fixed, nonnegative almost everywhere, nonzero as an \(L^\infty\) element, and compactly supported in the essential sense. Choose a fixed \(R>0\) such that \(v=0\) almost everywhere outside \([-R,R]\). For \(L>2R\), consider the Dirichlet operator
\[
H_L=-\frac{d^2}{dx^2}+v,\qquad
\mathcal D(H_L)=H^2((-L/2,L/2))\cap H^1_0((-L/2,L/2)).
\]
Let \(\varepsilon_0(L)<\varepsilon_1(L)\) be its two lowest eigenvalues, and set \(\Gamma_v(L)=\varepsilon_1(L)-\varepsilon_0(L)\).

For the equation \(-u''+vu=Eu\), define the central transfer matrix by
\[
\binom{u(R)}{u'(R)}=M_R(E)\binom{u(-R)}{u'(-R)},\qquad
M_R(0)=\begin{pmatrix}A_0&B_0\\C_0&D_0\end{pmatrix}.
\]
Then \(C_0>0\), and
\[
\boxed{\displaystyle
\Gamma_v(L)=\frac{K_v}{L^3}+O_v(L^{-4}),\qquad
K_v=16\pi^2\frac{\sqrt{(A_0-D_0)^2+4}}{C_0}>0 .
}
\tag{1}
\]
The constant \(K_v\) is independent of the choice of the symmetric enclosing interval. In particular, there are \(c_v,C_v>0\) and \(L_v>0\) such that
\[
c_v L^{-3}\leq \Gamma_v(L)\leq C_vL^{-3}
\qquad (L\geq L_v).
\tag{2}
\]

Here and throughout, “nonzero” means not equal to zero almost everywhere; it does not mean that \(v>0\) almost everywhere. The support can have gaps and \(v\) need not be continuous, piecewise constant, even, bounded away from zero on its support, or positive on an open interval. All asymptotic estimates hold for the single fixed potential. We do not claim uniformity over all such potentials.

## 2. Volterra construction and analytic dependence on energy

Put \(J=[-R,R]\), \(S=2R\), and
\[
Q_E(x)=\begin{pmatrix}0&1\\v(x)-E&0\end{pmatrix}.
\]
Use column state vectors \(Y=(u,u')^{\mathsf T}\), so \(Y'=Q_EY\) almost everywhere. We allow complex \(E\) in this section. The matrix fundamental solution with initial value the identity is constructed from the Volterra equation
\[
\Phi_E(x)=I+\int_{-R}^x Q_E(t)\Phi_E(t)\,dt .
\tag{3}
\]
For clarity, let \(\Phi_{E,0}(x)=I\) and define
\[
\Phi_{E,n+1}(x)=\int_{-R}^x Q_E(t)\Phi_{E,n}(t)\,dt .
\]
For every \(T>0\) there is a constant \(q_T<\infty\) such that \(\|Q_E(x)\|\le q_T\) almost everywhere on \(J\), uniformly for \(|E|\le T\), in a fixed submultiplicative matrix norm with \(\|I\|=1\). Inductively,
\[
\|\Phi_{E,n}(x)\|\leq \frac{q_T^n(x+R)^n}{n!}.
\]
Thus the sum \(\Phi_E(x)=\sum_{n=0}^{\infty}\Phi_{E,n}(x)\) converges uniformly for \(x\in J\) and \(E\) in any compact disk. Integrating term by term proves (3). Its entries are absolutely continuous in \(x\) and solve the first-order system almost everywhere. Uniqueness follows, for example, by iterating the Volterra equation for the difference of two solutions: the supremum of the difference is bounded by itself times \(q_T^n S^n/n!\) for every \(n\), hence is zero.

Each iterated-integral entry is a polynomial in \(E\), since the coefficients of \(Q_E\) are affine in \(E\). The locally uniform convergence therefore proves that every entry of
\[
M_R(E):=\Phi_E(R)=\begin{pmatrix}A(E)&B(E)\\C(E)&D(E)\end{pmatrix}
\tag{4}
\]
is entire in \(E\). In particular all entries are real analytic for real \(E\), and real-valued there. This proof does not use differentiability of \(v\) or any approximation in the potential.

The two columns of \(\Phi_E\) are the state vectors of the solutions \(u_1,u_2\) with left data \((1,0)\) and \((0,1)\), respectively. They have absolutely continuous first derivatives, and \(u_j''=(v-E)u_j\) almost everywhere. Their Wronskian
\[
W(x)=u_1(x)u_2'(x)-u_1'(x)u_2(x)
\]
is absolutely continuous and has derivative
\[
W'(x)=u_1(x)(v(x)-E)u_2(x)-(v(x)-E)u_1(x)u_2(x)=0
\]
almost everywhere. Since \(W(-R)=1\), it is identically one. Consequently
\[
A(E)D(E)-B(E)C(E)=1.
\tag{5}
\]
This also proves invertibility and the exact propagation property.

### Zero-energy positivity

Set \(m=\int_{-R}^{R}v(x)\,dx\). By nonnegativity and nonzero essential mass, \(m>0\). At \(E=0\), the matrix \(Q_0(x)\) has nonnegative entries almost everywhere. Every term of the Volterra series is therefore entrywise nonnegative. In particular, retaining only the identity and first integral gives
\[
M_R(0)\ \geq_{\rm entrywise}\
I+\int_{-R}^{R}Q_0(x)\,dx
=\begin{pmatrix}1&S\\m&1\end{pmatrix}.
\tag{6}
\]
It follows that \(A_0,D_0\ge1\), \(B_0\ge S>0\), and \(C_0\ge m>0\).

Equivalently, the first scalar solution satisfies
\[
u_1(x)=1+\int_{-R}^x(x-t)v(t)u_1(t)\,dt,\qquad
u_1'(R)=\int_{-R}^Rv(t)u_1(t)\,dt\ge m.
\]
Indeed \(u_1(x)\ge1\) also follows from the nonnegative Volterra series. This confirms the sign of the transfer entry \(C_0=u_1'(R)\), with the prescribed left-to-right state convention.

By continuity, there is a fixed \(E_*>0\) such that \(A(E),B(E),C(E),D(E)>0\) for all \(0\le E\le E_*\). No assertion of entrywise positivity for arbitrary positive \(E\) is needed.

## 3. Central Neumann coercivity and the spectral window

The Dirichlet Laplacian on the bounded interval is self-adjoint with compact resolvent, and the bounded real multiplication operator \(v\) preserves self-adjointness on its domain and compactness of the resolvent. Its closed quadratic form is
\[
\mathfrak h_L[u]=\int_{-L/2}^{L/2}(|u'|^2+v|u|^2)\,dx,
\qquad u\in H^1_0((-L/2,L/2)).
\]
The eigenvalues are positive by the Dirichlet Poincaré inequality and nonnegativity of \(v\). They are simple: the eigenfunction solves the first-order initial-value problem above, the left Dirichlet condition fixes its initial state to \((0,u'(-L/2))^{\mathsf T}\), and uniqueness implies a one-dimensional eigenspace. Self-adjointness rules out further algebraic multiplicity.

A key point is that the fixed central Neumann form is coercive even if \(v\) has arbitrarily many zero regions. For \(u\in H^1(J)\), use its absolutely continuous representative. For any \(x,y\in J\), Cauchy–Schwarz yields
\[
|u(x)-u(y)|^2\le S\int_J |u'|^2,
\qquad
|u(x)|^2\le 2|u(y)|^2+2S\int_J|u'|^2 .
\]
Integrate this inequality in \(y\) against \(v(y)/m\), then in \(x\) against Lebesgue measure. The result is
\[
\|u\|_{L^2(J)}^2
\le \frac{2S}{m}\int_Jv|u|^2+2S^2\int_J|u'|^2
\le K_N\int_J(|u'|^2+v|u|^2),
\tag{7}
\]
where \(K_N=\max(2S/m,2S^2)\) is finite and positive. In particular the lowest eigenvalue of the central Neumann operator is at least \(K_N^{-1}>0\). The argument also applies to complex-valued \(u\).

Let
\[
a=L/2-R>0.
\]
Insert Neumann cuts at \(-R\) and \(R\). The resulting direct-sum quadratic form has domain
\[
\{u_-\in H^1((-L/2,-R)):u_-(-L/2)=0\}
\ \oplus H^1((-R,R))\
\oplus\{u_+\in H^1((R,L/2)):u_+(L/2)=0\}.
\]
On restrictions of original form-domain functions its energy and \(L^2\) norm coincide with those of the original form. The direct-sum form domain is larger because continuity across the cuts is no longer required. The min–max principle therefore bounds the original eigenvalues from below by the corresponding direct-sum eigenvalues, including multiplicities.

The two exterior components are free Dirichlet–Neumann intervals of length \(a\), each with lowest eigenvalue \(\pi^2/(4a^2)\) and next eigenvalue \(9\pi^2/(4a^2)\). For sufficiently large \(a\), the central lower bound \(K_N^{-1}\) exceeds \(\pi^2/(4a^2)\). Thus the two smallest direct-sum eigenvalues are both \(\pi^2/(4a^2)\), which gives
\[
\varepsilon_0(L),\varepsilon_1(L)\ge \frac{\pi^2}{4a^2}.
\tag{8}
\]

For the upper bound, take the first Dirichlet sine mode on each of the two free exterior intervals and extend both by zero elsewhere. The extensions belong to \(H^1_0((-L/2,L/2))\) (they have zero trace at the cuts), and their supports are disjoint. Every nonzero element of their two-dimensional span has Rayleigh quotient \(\pi^2/a^2\), because the potential is zero there almost everywhere. Min–max gives
\[
\varepsilon_1(L)\le \frac{\pi^2}{a^2}.
\tag{9}
\]

Putting \(k_j=\sqrt{\varepsilon_j(L)}\) for \(j=0,1\), we obtain, for all sufficiently large \(a\),
\[
\frac{\pi}{2a}\le k_0<k_1\le\frac{\pi}{a}.
\tag{10}
\]
Increase the threshold on \(a\) so that \(\pi^2/a^2\le E_*\). In particular the energies of interest lie entirely in the analytic positive-entry region constructed above.

## 4. Exact Dirichlet characteristic equation

For a free interval of length \(a\), the left-to-right propagation matrix at \(E=k^2>0\) is
\[
F(a;E)=\begin{pmatrix}
\cos(ka)&\sin(ka)/k\\
-k\sin(ka)&\cos(ka)
\end{pmatrix}.
\tag{11}
\]
Its determinant is one. This formula follows from the two elementary solutions of the free equation. The total transfer is
\[
\mathcal T_L(E)=F(a;E)M_R(E)F(a;E).
\tag{12}
\]
The rightmost \(F\) acts on the state first, then \(M_R\) propagates from \(-R\) to \(R\), then the leftmost \(F\) propagates to \(L/2\). The geometric center refers to the enclosing interval, not to symmetry of the potential.

For the nontrivial solution with initial state \((0,1)^{\mathsf T}\) at \(-L/2\), the right Dirichlet condition is equivalent to \((\mathcal T_L(E))_{12}=0\). Conversely a zero of this entry produces a nontrivial Dirichlet eigenfunction: the propagated solution is \(C^1\), its first derivative is absolutely continuous, and its second derivative equals \((v-E)u\) almost everywhere. On the finite interval this derivative is in \(L^2\); the solution consequently belongs to the operator domain and solves the eigenvalue equation. This proves both directions of the characteristic condition without extra interface hypotheses.

Write \(c=\cos(ka)\) and \(s=\sin(ka)\). Multiplication of the matrices in (12), or evaluation against the first row and second column of the two \(F\)'s, gives
\[
\mathcal D_L(E):=(\mathcal T_L(E))_{12}
=B(E)c^2+\frac{C(E)}{k^2}s^2+
\frac{A(E)+D(E)}{k}sc.
\tag{13}
\]
At \(ka=\pi/2\) this equals \(C(E)/k^2>0\), and at \(ka=\pi\) it equals \(B(E)>0\). Thus neither endpoint of (10) is an eigenvalue.

For \(c\ne0\) set \(z=\tan(ka)/k\). Equation (13) is equivalent to
\[
C(E)z^2+(A(E)+D(E))z+B(E)=0.
\tag{14}
\]
By (5) its discriminant is
\[
\Delta(E)=(A(E)+D(E))^2-4B(E)C(E)
=(A(E)-D(E))^2+4.
\tag{15}
\]
In the real low-energy region it is strictly positive. Its two roots are
\[
z_\pm(E)=\frac{-(A(E)+D(E))\pm\sqrt{(A(E)-D(E))^2+4}}{2C(E)}.
\tag{16}
\]
Use the positive real square root, and the minus sign for \(z_-\). Since \(B,C>0\), the product of the roots is positive; since \(A+D>0\), their sum is negative. Hence
\[
z_-(E)<z_+(E)<0,\qquad 0\le E\le E_* .
\tag{17}
\]
Shrinking \(E_*\) if necessary, \(z_\pm\) are real analytic on an open neighborhood of \([0,E_*]\), by (4), (15), and the positive denominator. In particular their values and first derivatives there are bounded by constants depending on \(v,R\). These are the two energy-dependent impedance branches, and the exact eigenvalue condition in the interior of (10) is
\[
\tan(ka)=k z_-(k^2)\quad\hbox{or}\quad
\tan(ka)=k z_+(k^2).
\tag{18}
\]

## 5. Exactly one root per branch and their ordering

On the interval \(I_a=(\pi/(2a),\pi/a)\), the phase \(ka-\pi\) belongs to \((-\pi/2,0)\). Using the principal real arctangent, each equation (18) is equivalent on this interval to
\[
f_\pm(k):=ak-\pi-\arctan(k z_\pm(k^2))=0 .
\tag{19}
\]
The choice of the multiple of \(\pi\) is fixed by (10) and the endpoint exclusions; we have not replaced the tangent equation by an arctangent relation on an unspecified branch.

For \(k\) in the closed interval with these endpoints, differentiation yields
\[
f_\pm'(k)=a-\frac{z_\pm(k^2)+2k^2z_\pm'(k^2)}
                         {1+k^2 z_\pm(k^2)^2}.
\tag{20}
\]
The second term is bounded independently of \(a\) for large \(a\); hence \(f_\pm'\) is strictly positive throughout the interval for sufficiently large \(a\). At the left endpoint, the principal arctangent of a finite real number is greater than \(-\pi/2\), so
\[
f_\pm(\pi/(2a))=-\pi/2-\arctan\big((\pi/(2a))z_\pm(\pi^2/(4a^2))\big)<0.
\]
At the right endpoint the argument of the arctangent is strictly negative by (17), so
\[
f_\pm(\pi/a)=-\arctan\big((\pi/a)z_\pm(\pi^2/a^2)\big)>0.
\]
The intermediate value theorem and strict monotonicity prove that each branch has one and only one root \(k_\pm\in I_a\).

Moreover for all \(k>0\) in this interval \(z_-(k^2)<z_+(k^2)\), so \(f_-(k)>f_+(k)\). Evaluating at \(k_-\) gives \(f_+(k_-)<0\), and strict increase of \(f_+\) shows \(k_-<k_+\). Both roots are actual eigenvalues by the characteristic equivalence, and they are the only roots in \(I_a\), because (14) has precisely the two distinct branches and (19) accounts for each. The spectral bounds (10) and the absence of zeros at the endpoints force
\[
\varepsilon_0(L)=k_-^2,\qquad\varepsilon_1(L)=k_+^2 .
\tag{21}
\]

Notice that the argument does not rely on parity of the eigenfunctions or on \(v\) being bounded away from zero. The central coercivity step excludes spurious identification of two roots as the first two eigenvalues.

## 6. The asymptotic gap

Let \(z_\pm^0=z_\pm(0)\). By analyticity at zero,
\[
z_\pm(k^2)=z_\pm^0+O_{v,R}(k^2).
\]
By (10)–(21) we have \(k_\pm=O(a^{-1})\). For each of the two roots, the principal-arctangent relation (19) and \(\arctan t=t+O(t^3)\) for \(t\to0\) give
\[
ak_\pm=\pi+k_\pm z_\pm^0+O_{v,R}(a^{-3}).
\]
As \(a-z_\pm^0\sim a\), division and expansion of the reciprocal yield
\[
k_\pm=\frac{\pi}{a-z_\pm^0}+O_{v,R}(a^{-4})
=\frac{\pi}{a}+\frac{\pi z_\pm^0}{a^2}+O_{v,R}(a^{-3}).
\tag{22}
\]
In particular,
\[
\begin{aligned}
k_+-k_-&=\frac{\pi(z_+^0-z_-^0)}{a^2}+O_{v,R}(a^{-3}),\\
k_++k_-&=\frac{2\pi}{a}+O_{v,R}(a^{-2}).
\end{aligned}
\]
Multiplying these equations and using (21) proves
\[
\Gamma_v(L)
=\frac{2\pi^2}{a^3}(z_+^0-z_-^0)+O_{v,R}(a^{-4}).
\tag{23}
\]
The zero-energy root separation from (16) is
\[
z_+^0-z_-^0=\frac{\sqrt{(A_0-D_0)^2+4}}{C_0}>0.
\tag{24}
\]
Finally \(a=(L-2R)/2\), so \(a^{-3}=8L^{-3}+O_R(L^{-4})\) and \(a^{-4}=O_R(L^{-4})\). Substitution into (23) proves (1). The error constants and all thresholds are finite for the fixed \(v\) and fixed enclosing \(R\).

Since \(L^3\Gamma_v(L)=K_v+O_v(L^{-1})\) and \(K_v>0\), taking \(L_v\) sufficiently large makes the scaled gap lie in \([K_v/2,3K_v/2]\). Thus \(c_v=K_v/2\) and \(C_v=3K_v/2\), for example, establish (2).

## 7. Independence of the enclosing interval and the displaced-support formula

For \(R'>R\) both enclosing intervals contain the potential. Put \(t=R'-R\). The free zero-energy matrix is
\[
F(t;0)=\begin{pmatrix}1&t\\0&1\end{pmatrix}.
\]
The enlarged transfer is \(M_{R'}(0)=F(t;0)M_R(0)F(t;0)\), with multiplication on both sides because a free segment is added on each side. Its entries are
\[
A'_0=A_0+tC_0,\quad D'_0=D_0+tC_0,\quad C'_0=C_0,\quad
B'_0=B_0+t(A_0+D_0)+t^2 C_0.
\tag{25}
\]
Both \(A_0-D_0\) and \(C_0\) are invariant. This proves that \(K_v\) does not depend on the symmetric enclosing interval. Two arbitrary valid choices of \(R\) can both be compared with a larger one.

For comparison with the earlier finite-layer notes, one may also take any fixed interval \([\ell,r]\), \(\ell<r\), enclosing the essential support. Write its left-to-right zero-energy transfer as
\[
M_{\ell,r}(0)=\begin{pmatrix}A&B\\C&D\end{pmatrix},
\qquad x_*=(\ell+r)/2.
\]
Choose \(R\) large enough that \([-R,R]\) contains \([\ell,r]\). With the two nonnegative padding lengths \(p=R+\ell\), \(q=R-r\), the padded zero-energy transfer is
\[
M_R(0)=F(q;0)M_{\ell,r}(0)F(p;0).
\]
Direct multiplication gives \(C_0=C\), \(A_0=A+qC\), \(D_0=D+pC\). Therefore
\[
\boxed{\displaystyle
K_v=16\pi^2\frac{\sqrt{(A-D-2x_* C)^2+4}}{C}.}
\tag{26}
\]
The displacement term has the indicated sign with the left-to-right column-state convention. Formula (26) is exactly the constant derived for three and finitely many positive layers, now obtained without any piecewise-constant hypothesis. Choosing the symmetric enclosing interval in the proof avoids needing to assign signs to the conjugated impedance branches of an asymmetric interval.

### Checks on special cases

For the centered rectangle \(v=V\mathbf1_{[-b,b]}\), \(V,b>0\), use \(R=b\). Its transfer at zero is
\[
M_b(0)=
\begin{pmatrix}
\cosh(2b\sqrt V)&\sinh(2b\sqrt V)/\sqrt V\\
\sqrt V\sinh(2b\sqrt V)&\cosh(2b\sqrt V)
\end{pmatrix}.
\]
Here \(A_0=D_0\), hence
\[
K_v=\frac{32\pi^2}{\sqrt V\,\sinh(2b\sqrt V)}.
\]
This agrees with the constant obtained in the symmetric specialization of the earlier two-layer calculation. The excluded case \(v=0\) has \(C_0=0\); its exact gap is \(3\pi^2/L^2\), so the nonzero hypothesis is genuinely needed.

## 8. Original conjecture and later literature

Primary sources were checked on 28 November 2026. The mathematical comparison is separate from any claim of novelty.

1. Joachim Kerner and Matthias Täufer, *On the spectral gap of one-dimensional Schrödinger operators on large intervals*, Archiv der Mathematik **123**, 641–652 (2024), DOI [10.1007/s00013-024-02060-3](https://doi.org/10.1007/s00013-024-02060-3), version of record 2 November 2024 ([full publisher HTML](https://link.springer.com/article/10.1007/s00013-024-02060-3)). Read the model, Theorem 5, Proposition 9 and the full Remark 10. Theorem 5 proves \(L^2\Gamma_v(L)\to0\) under a sufficiently fast power-decay assumption, including compact support. Proposition 9 gives positive two-sided \(L^{-3}\) bounds for the centered symmetric rectangular barrier. Remark 10 (p. 650) explicitly proposes the same order for all bounded nonnegative nonzero compactly supported potentials. It then tentatively suggests weakening nonnegativity to positive integral. The theorem (1) above covers the first assertion in its full stated class, with a positive limiting constant. It does not address that further suggestion or noncompact decaying potentials. The original [arXiv:2012.09060](https://arxiv.org/abs/2012.09060) manuscript, first posted 16 December 2020, also contains the same conjecture as Remark 2.10 following Proposition 2.9; those passages and Theorem 2.5 were checked.
2. Joachim Kerner, *Lower bounds on the spectral gap of one-dimensional Schrödinger operators*, Archiv der Mathematik **119**, 613–622 (2022), DOI [10.1007/s00013-022-01786-2](https://doi.org/10.1007/s00013-022-01786-2), version of record 12 October 2022. The model and general lower-bound theorem were read in the publisher's full HTML. Its operator has Neumann boundary conditions at the exterior endpoints, rather than the Dirichlet conditions in (1); its general bound does not establish the requested Dirichlet cubic rate.
3. Joachim Kerner and Pavlo Yatsyna, *On the Spectral Gap of a Discrete Schrödinger Operator on the Path Graph in the Limit of Large Volume*, Complex Analysis and Operator Theory **19**, 115 (2025), DOI [10.1007/s11785-025-01738-y](https://doi.org/10.1007/s11785-025-01738-y), version of record 24 June 2025. The graph model, gap statement, and discussion of compactly supported extensions were checked in the publisher's article. The operator is a finite-dimensional weighted path-graph Laplacian plus an external potential, not the continuum Dirichlet operator.
4. Matthias Hofmann, Joachim Kerner, and Maximilian Pechmann, *On the Asymptotic Behavior of the Spectral Gap for Discrete Schrödinger Operators*, DOI [10.1177/09217134261465640](https://doi.org/10.1177/09217134261465640), published online 15 July 2026; [arXiv:2508.16353](https://arxiv.org/abs/2508.16353), first posted 22 August 2025, accessible manuscript dated 22 March 2026. Read the introduction, model, Section 4 (Theorem 7, Corollary 9 and the concluding discussion), and the journal publication metadata. Its resolved conjecture is the discrete one in the 2025 path-graph article. The conclusion of the accessible March 2026 manuscript explicitly distinguishes its discrete result from the 2024 continuum symmetric-step result, and mentions the quartic lower bounds from the earlier continuum Neumann work. Theorem 7 also restricts its nontrivial general discrete lower bound to small total coupling or the single-site case. Neither the discrete resolution nor its continuum comparison constitutes a proof of the full Dirichlet result in (1). The separately requested arXiv HTML endpoint was inaccessible, but the manuscript text was available through the arXiv record; we did not audit every proof in the final journal version.

Targeted searches included the original title and authors combined with “Remark 10”, “compact support”, “spectral gap”, “conjecture”, “Dirichlet”, “transfer matrix”, and cubic decay; the follow-up search covered the 2025–2026 discrete papers and their relationship to the continuum problem. No equivalent continuum theorem was located in this bounded search. This is not an exhaustive bibliographic review and does not establish external priority, even though the comparison with the published conjecture is exact.

## 9. Adversarial proof audit and remaining scope

- Nonzero as an \(L^\infty\) element and nonnegative almost everywhere imply \(m>0\); otherwise both (6) and (7) could fail. Compact support gives a fixed interval with free exterior pieces. No limit in \(v\) or change of support with \(L\) has been used.
- The matrix series proves analyticity in the energy \(E\), not merely in \(k=\sqrt E\). This is what justifies the \(O(k^2)\) replacement of each impedance by its zero-energy value in (22).
- The Wronskian is constant for absolutely continuous solution states, so (5) remains valid for merely measurable bounded potentials. Its sign is fixed by the initial identity matrix.
- The positivity argument uses \(E=0\) and continuity to obtain a small fixed positive-energy range. It never assumes \(v(x)-E\ge0\) almost everywhere for \(E>0\).
- The Neumann form inequality (7) replaces the lower bound by the smallest positive layer height from the finite-layer argument. It is independent of how much of the central interval is free.
- The exact characteristic equation preserves the state order and avoids dividing by a vanishing cosine: the potential poles at \(ka=\pi/2\) are excluded directly in (13). The phase \(\pi\) is justified by the min–max spectral window and by the two endpoints; one root per branch and the ordering are proved explicitly.
- The product formula (23) gives the factor \(2\pi^2\) in \(a^{-3}\), and the conversion \(a=(L-2R)/2\) supplies the factor eight, producing \(16\pi^2\). No finite-precision computation is used as a premise.
- The proof applies to fixed bounded nonnegative compactly supported potentials only. The speculative sign-changing positive-average extension in Remark 10, noncompact decay, singular measure-valued interactions, and \(L\)-dependent potentials are outside its scope.
- The conventional argument uses standard one-dimensional operator theory (bounded perturbations, compact resolvent, Sobolev representatives, min–max). All nonstandard quantitative and analytic-transfer steps are proved above. No Lean code, Lean build, or transitive axiom audit has been performed. Independent review and any subsequent formalization must refer to this precise operator-theoretic theorem rather than only its transfer-matrix algebra.
