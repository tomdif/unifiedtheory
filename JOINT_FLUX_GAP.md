# A gap when winding, matter and shape compete

21 December 2026 · [Exact comparisons](scripts/joint_flux_gap.py) · [Numbers](data/joint_flux_gap.json) · [Lean inequalities](UnifiedTheory/Audit/JointFluxGap.lean)

What changes when the shape can move between readouts and we compare **all** windings at a common energy zero? The cheapest excitation changes from a local winding cost to the bottom of a continuous spectrum. There is still a gap. A small gauge-invariant hopping term then selects one state from the four ground states and creates a much smaller gap.

| System at $g=.83$, $J=3$, $c=.005$ | Ground multiplicity | First gap |
|---|---:|---:|
| Gauge, rings and marker at the fixed center | 4 | $[0.481253440106,0.481253440107]$ in the fixed Hamiltonian units |
| All winding sectors with the moving scalar shape below | 4 | $[0.094591445160,0.094591560200]$ per hop |
| Same transfer retaining the accumulated angle | 4 | $[0.093395318322,0.093395570839]$ in log modulus per hop |
| Scalar generator with six-cycle hopping, $0<\epsilon\le10^{-4}$ | **1** | **at least $0.18\epsilon^2$** per hop |

These are separate models. Here one internal hop is assigned one unit of gauge and fermion heat evolution. The marker is traced at fixed shape on each readout. That time choice, the [neutral fermion rings](WINDING_VACUUM_SELECTION.md), and the final hopping interaction are extra physical inputs. This calculation does not derive a time calibration, fully mobile quantum markers, or a continuum Yang–Mills mass.

## 1. All sectors with absolute weights

Use the [arm Hamiltonian](WINDING_HAMILTONIAN_GAP.md) $H_w$ and the [four-site fermion ring](WINDING_VACUUM_SELECTION.md#2-a-local-way-to-reverse-the-preference) $F(w)$ with their full spectra. Subtract the **same** reference $E_{0,0}+2J$ per arm and put
$$
 G_w=H_w-E_{0,0}+F(w)-2J,\qquad
 \delta_j=E_{j,0}-E_{0,0},\quad D=2J(\sqrt2-1),\quad A=D-\delta_1.
$$
The two summands act on independent spaces. The bottom of $G_w$ is $\delta_{|w|}-D\,{\bf1}_{w\ {\rm odd}}$. Electric winding sign is independent of the fermion number.

Let $T_0$ be the [free scalar shape hop](FREE_SHAPE_BRIDGE.md) with kernel $h^3$ and measure $du\,dv/(4\pi v^2)$ on $v>0$. Define the direct sum of one-hop transfers
$$
 \mathcal T=\bigoplus_{m,n\in\mathbb Z}
 e^{-G_m}\otimes e^{-G_n}\otimes B_{mn},\qquad
 B_{mn}=e^{-c C_{mn}/2}\ T_0\ e^{-c C_{mn}/2},
 \quad C_{mn}=\frac{m^2+n^2(u^2+v^2)}{v}.
$$
The outer factors multiply functions of the shape. We keep the entire clamped marker cost. Each scalar block is positive and injective by the [polynomial moment argument](SHAPE_TRANSFER_GAP.md#1-which-spectrum-controls-a-long-clock). It also works without confinement because $(1-|z|^2)^3d\mu$ is finite. The gauge energies grow quadratically with winding, so the total transfer is bounded and injective. Its logarithm has a dense spectral domain.

### The free and one-winding edges

Write $N=4/\pi$. The free norm is exactly $N$. Indeed the kernel is
$$
 h^3=\frac{(4vv')^{3/2}}{[(u-u')^2+(v+v')^2]^{3/2}} .
$$
Integrating first in $u'$ gives $T_0\sqrt v=N\sqrt v$, hence the Schur upper bound. For the lower bound restrict $\sqrt v$ to $|\log v|\le R,\ |u|\le e^{2R}$. In its Rayleigh quotient set $u'=u+v\xi,\ v'=v\eta$. For fixed $\xi,\eta$ the fraction of lost overlap, measured in $du\,d\log v$, is at most $|\log\eta|/(2R)+|\xi|e^{-R}/2$. The remaining integrable weight has total mass $N$ by the same row identity. Dominated convergence gives the lower bound.

With exactly one nonzero winding the norm stays $N$. Dilations, or inversion followed by dilation, make the two multiplying factors tend uniformly to one on each compact test support. They strictly decrease the norm of every nonzero vector. Consequently this edge is not an eigenvalue. The free edge is likewise unattained by translation invariance and strict kernel positivity. In each case the edge belongs to the continuous spectrum.

### The two-winding block

For $|m|=|n|=1$ we have $C=2\cosh r=2+4x$, $x=\sinh^2(r/2)$. Hence
$$
 B_{11}=e^{-2c} A_0,\qquad L=\|A_0\|\in[.86927346,.86927356]
$$
at $\lambda=2c=.01$ in the [confined clock](SHAPE_TRANSFER_GAP.md). In particular $e^{-2c}$ must be retained. Its positive normalized ground shape $f$ is the same for all four signs.

At each fixed parity, reducing an even magnitude to zero or an odd one to one lowers both the arm energy and the pointwise shape price. The change of shape norm follows by testing nonnegative functions against the positive kernel. For a discarded magnitude $j\ge2$ the gauge saving alone is at least $23g^2 j^2/8-3g^2>5$ at the chosen coupling. Thus only three candidate log floors remain, measured relative to the free two-zero-sector edge $-\log N$.

| Magnitudes | Relative floor | Nature |
|---|---:|---|
| $(0,0)$ | $0$ | Continuous edge |
| $(1,0)$ or $(0,1)$ | $-A$ | Continuous edge |
| $(1,1)$ | $-2A+C_*$ | Simple eigenvalue per sign pair |

Here $C_*=2c+\log(N/L)\in[.391661879906,.391661994946]$. The selected sector wins precisely when $A>C_*$, with threshold
$$
 J_*=\frac{\delta_1+C_*}{2(\sqrt2-1)}
 \in[2.885817886240,2.885818025105].
$$
At equality the selected eigenvectors sit at the edge, with no positive gap. Below it the bottom is unattained. This threshold includes the cost of confining a fluctuating shape, which is absent from a comparison of the classical minima alone.

## 2. Identifying the first excitation

At $J=3$ the nearest competing edge lies at
$$
 d_{\rm axis}=A-C_*\in[.094591445160,.094591560200]
$$
above the four-dimensional ground space. Within a selected block the first shape log gap exceeds $.22499$, the gauge gap exceeds $1.5365$, and the fermion spacing is $\sqrt2 J$. Tensor factors add in log energy. Thus the one-winding continuous edge is the actual scalar gap, even though a winding-preserving observation inside one selected sector cannot see it.

For the accumulated-angle transfer the free and one-winding norms are unchanged by scalar domination and inclusion of harmonic zero. Within the selected sectors the leading $m_{\rm angle}=\pm1$ modes give a log gap below $.093396$. They precede the axis edge. We claim a gap in modulus for this lift. For the rest of the proof we use only the positive **scalar** transfer.

## 3. Letting the six-cycles fluctuate

Normalize the scalar generator by
$$
 H=-\log(\mathcal T/\|\mathcal T\|),\quad
 V=S_1+S_1^*+S_2+S_2^*,\qquad H_\epsilon=H-\epsilon V.
$$
The unitary $S_i$ raises $w_i$ by one at fixed bypass current $k_i$, Fock state and shape. In the original currents it is multiplication by the oriented six-link Wilson loop, preserving Gauss balance. Using a nonnegative magnetic energy instead adds the common constant $4\epsilon$. This term changes the dynamics. It is absent from the original square-only generator. We still conserve each ring's particle number.

Let $P$ project on the four scalar ground vectors, $Q=1-P$, $d=.09$. We have $QHQ\ge dQ$, $\|V\|\le4$ and $PVP=0$. Each reflection $(w_i,k_i)\mapsto(-w_i,-k_i)$ commutes with $H_\epsilon$. Orient the basis of $P$ with positive rotor ground vectors and identical ring and shape vectors at both signs. Each of the four reflection characters has exactly one dimension of $P$. Within each character the ground trial energy is zero, while the orthogonal complement has energy at least $d-4\epsilon>0$. Min-max therefore gives one simple eigenvalue $z_\chi\le0$ in each character and no other spectrum below $d-4\epsilon$.

### An explicit nonzero matrix element

Define the second-order matrix
$$
 K=PVQ(QHQ)^{-1}QVP .
$$
By the reflections and two possible shifts, $K=aI+b_1X_1+b_2X_2$ where $X_i$ exchanges the two signs of winding $i$. Two moves cannot reverse both signs. To reverse one, the intermediate winding must be zero on that arm. We show **$b_i>1/10$**.

Write $\psi_\pm$ for the normalized rotor ground vectors at $\pm1$, $\xi$ for their common odd-winding ring ground vector, and $B_{\rm axis}$ for the intermediate shape factor. Integrate the heat operator from $t=0$ to infinity to obtain the inverse on $Q$. The off-diagonal integrand is
$$
 e^{-t d_{\rm axis}}
 \langle\psi_-,e^{-t(H_0-E_{0,0})}\psi_+\rangle
 \langle\xi,e^{-t(F(0)-2J)}\xi\rangle
 \langle f,(B_{\rm axis}/N)^t f\rangle .
$$
The unchanged arm contributes one. The three displayed factors are nonnegative. We bound them on $0\le t\le1$.

* The neutral rotor heat kernel is entrywise nonnegative from its bounded positive hopping in the heat expansion. Keep just the $k=k'=0$ term with no jumps. This gives at least $p e^{-t(g^{-2}-E_{0,0})}$ with $p=|\psi_+(0)|^2=|\psi_-(0)|^2$. Testing the unit rotor at site zero gives $3g^2+g^{-2}\ge pE_{1,0}+(1-p)E_{1,1}$. The [level enclosures](WINDING_HAMILTONIAN_GAP.md#2-an-interval-with-no-omitted-current-error) imply $p>1/2$ and $g^{-2}-E_{0,0}<.6$.
* In the odd-winding ground state each of the four **signed** bond kinetic expectations equals $-J/\sqrt2$ by the uniform-twist gauge and translation symmetry. Reversing one sign gives $\langle\xi,F(0)\xi\rangle=(4-\sqrt2)J$. Jensen's inequality bounds the heat expectation below by $e^{-t(2-\sqrt2)J}$, whose exponent coefficient is below two.
* For $0\le y\le1$ and $0<t\le1$, $y^t\ge y$. By spectral calculus and pointwise kernel domination on the positive vector $f$, the last expectation is at least $\langle f,B_{\rm axis} f\rangle/N\ge e^{-2c}L/N>2/3$. We need no assertion about the sign of a fractional-power kernel.

As $d_{\rm axis}<.1$, the integrand exceeds $e^{-3t}/3$ on this interval. Thus $b_i>(1-e^{-3})/9>1/10$. The largest eigenvalue of $K$ belongs to the even-even character. Its separation from every other character exceeds $1/5$.

### Bounding all orders

The Schur complement of the $Q$ block gives
$$
 z_\chi=-\epsilon^2 K_\chi(\epsilon,z_\chi),\qquad
 K(\epsilon,z)=PVQ(QHQ-\epsilon QVQ-zQ)^{-1}QVP ,
$$
where the subscript takes the scalar on the character. Hence $|z_\chi|\le Z=16\epsilon^2/(d-4\epsilon)$. Let $R=(QHQ)^{-1}$ on $Q$ and $W=\epsilon QVQ+zQ$. Use the exact identity
$$
 (QHQ-W)^{-1}=R+RWR+RW(QHQ-W)^{-1}WR .
$$
The term linear in $\epsilon$ vanishes between the two outer $V$ factors. Total winding parity $(-1)^{m+n}$ commutes with $R$, is $+1$ on $P$ and anticommutes with every $V$. Thus
$$
 \|K(\epsilon,z_\chi)-K\|
 \le\frac{16}{d^2}\left[ Z+\frac{(4\epsilon+Z)^2}{d-4\epsilon}\right]
 \le\frac{100801}{14224896}<.01
 \quad(0<\epsilon\le10^{-4}).
$$
Subtracting two error bars from the character separation proves
$$
 \boxed{\ \text{unique even-even ground state},\qquad
 \operatorname{gap}(H_\epsilon)\ge .18\epsilon^2\ } .
$$
The other spectrum starts at least $d-4\epsilon$ above zero. At $\epsilon=10^{-4}$ the bound is $1.8\cdot10^{-9}$ per hop. This is a guaranteed minimum, with no claim of sharpness. The $Q$ equation gives $\|Q\Psi\|^2\le(4\epsilon/(d-4\epsilon))^2\le1/50176$ for the normalized ground state. Thus the probability of observing both unit magnitudes exceeds $0.99998$. The signs have equal weight, so each mean signed winding vanishes.

The construction gives coherent access between winding sectors at fixed particle numbers. It supplies neither dissipation nor a way to fill initially empty rings by number-conserving evolution. The model has a fixed finite spatial graph and an infinite shape space. Its near-degenerate modes illustrate the cost of coupling previously isolated sectors.

## 4. Checks

~~~sh
python3 -B scripts/winding_hamiltonian_gap.py
python3 -B scripts/shape_transfer_gap.py
python3 -B scripts/joint_flux_gap.py
lake build UnifiedTheory.Audit.JointFluxGap
lake env lean scripts/CheckJointFluxGap.lean
~~~

The joint script reads the two companion certificates. It uses integer square-root bounds, the alternating Machin formula for $\pi$, and the positive series for $2\operatorname{artanh}((x-1)/(x+1))$ with a geometric remainder for $\log x$. The last comparisons use fractions. Lean checks the stated finite scalar inequalities. The self-adjoint operator, heat, min-max and resolvent arguments remain written proofs.
