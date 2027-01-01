# What the finite Wilson scalars give for a two-cube pressure test

[Coupled corners](WILSON_COUPLED_CORNERS.md) · [Several sizes](WILSON_CLOCK_RECTANGLE_REVIEW.md) · [Pinned upstream tree](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM)

All sides below count lattice ticks. Use probability Haar, $S=\sum_f(1-\frac12\operatorname{Tr}U_f)$ and $F_b(n)=\log\int e^{-b S}$ on the periodic four-cube. The target is $\Delta_b(n)=16F_b(n)-F_b(2n)$ with **one** $b$ and $n/D$ bounded in physical units as the mesh denominator $D$ grows. A common log normalization per site cancels. This audit finds no numerical seed from the upstream estimates reviewed. It gives a finite way to propagate one reference estimate and quantifies the cost of comparing separately tuned histories.

## 1. Which scalar survives

Paths below are relative to the pinned YM directory.

* **Wilson/Law.lean** lines 55–76 and **RG/History.lean** lines 164–179, 201–249 give an exact identity. For a selected period $P$, mesh depth $N$, $D=D_N$, and any level $i\le N$, write $V_i=(PD_i)^4$, $v_i$ for the representation's scalar per site and $C_i$ for the integral of its density times $e^{-V_i v_i}$. Then
  $$
       F_{b_{N,P}}(PD)=V_i v_i+\log C_i .
  $$
  **FullVolume/Scalar.lean** lines 86–143 give a mesh-uniform positive lower bound on $C_i$ at fixed $i,P$, and $v_i\to-\infty$ there for simple gauge group. There is also a direct upper bound $\log C_i\le V_i\,\mathrm{exCost}_i$ from **Vac/Shelter.lean** lines 99–112 and **SectorNext/VACUUM_NORMALIZATION/Covered.lean** lines 239–251 since the forced allowance is at most one. The level band bounds this cost independently of $N$ for fixed $i$.
* In **SectorNext/VACUUM_NORMALIZATION**, **Stripped.lean** lines 67–81 and **Composition.lean** lines 19–47, 67–79 identify $J_i=V_i v_i-V_{i+1}v_{i+1}$ exactly as the log push of the stripped finer density at the identity field. Since $v_N=0$, the fine log partition equals $\log C_0+\sum_{i<N}J_i$. The finite terms are real. For instance **Ledger.lean** lines 97–123, under its chart hypotheses, includes a finite determinant and a remainder $z$ with $|z|\le V_i a_i$. Such separate bounds cost up to $32 V_i a_i$ in a doubling, even with common $a_i$.
* In the formal series calculation **WilsonBulk/Broadcast/Home.lean** lines 20–41, the finite expression "torch" includes the scalar. The comparison "arrival" concludes "dean", defined in **Broadcast/Court.lean** line 29 only for $n\ne0$. Here $n$ is the number of field legs. **WilsonBulk/Heat/Bath.lean** lines 32–48 distinguish the coupling index and explicitly remove $n=0$ in the cashless recursion. This comparison omits the field-independent coefficient.

The selected history shares path data across periods and fixes the bottom coupling. It indexes the bare coefficients by both $N,P$ (**Source/Construction.lean** lines 24–45). The shooting choice in **FullVolume/Stage/Rods.lean** lines 26–46 is made separately for each pair. Even the period list need only be strictly increasing in multiples of four (**Lattice/Scale.lean** lines 28–42, 67). Doubling and common bare coupling require justification. The proposed [matched continuation Y32](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/matching/stability.md#5-consequences-for-the-choice-of-bare-parameter) addresses common bare coupling under extra hypotheses. With such histories the exact scalar contribution to $\Delta$ is $\sum_i(16J_i(P)-J_i(2P))$. One still needs cancellation there and control of $16\log C_0(P)-\log C_0(2P)$. Independent bounds on the latter grow as $P^4$.

## 2. Retuning has a sign and a measurable cost

Let $b'$ be the large cube's own bare coefficient, $d=b'-b$ and $\mu_t$ the ordinary law on that large cube at $t$. Exactly,
$$
 \Delta_b(n)=16F_b(n)-F_{b'}(2n)
             -d\,\mathbb E_{\mu_{b'}}S-D_{\rm KL}(\mu_{b'}\Vert\mu_b).
 \tag{1}
$$
This follows by integrating the log density ratio. Thus the separate raw defect is an upper bound when $d\ge0$. A tangent correction using the measured large-cube plaquette gives an upper bound for either sign.

For $b,b'\in[B,2B]$ and $B$ large, writing $V=(2n)^4$, one has uniformly for $2n\ge4$
$$
 |F_{b'}(2n)-F_b(2n)|\ge cV |d|/B,\qquad
 D_{\rm KL}(\mu_{b'}\Vert\mu_b)\ge cV d^2/B^2 .                 \tag{2}
$$
Here is a direct proof. Choose at least $V/7$ parallel links sharing no face by greedy selection (at most six conflicting neighbors). Given the rest these links are independent. Each contributes $6-h\cdot u$ with $u\in S^3$, $|h|\le6$, and conditional density proportional to $e^{t h\cdot u}$. For $|h|\ge3$, the variable $x=t(|h|-h\cdot u)$ has density proportional to
$e^{-x}\sqrt{x(2-x/(t|h|))}$ on $[0,2t|h|]$. It gives uniformly positive mass to both $[1/4,1/2]$ and $[1,2]$ by direct integration. Hence the mean cost is at least $c/t$ and the variance at least $c/t^2$. For $|h|<3$ the cost exceeds three, so the mean bound still holds.

At most $\mathbb E_{\mu_t}S/3$ chosen links in expectation have $|h|<3$. This is $o(V)$ uniformly, since convexity gives $t\mathbb E_{\mu_t}S\le -F_t(2n)\le C V\log t$ by restricting all links to identity balls of radius $t^{-1/2}$. Conditional variance therefore gives $\operatorname{Var}_{\mu_t} S\ge cV/t^2$. Integrating $F'=-\mathbb E S$ and $F''=\operatorname{Var} S$ proves (2), the second via the tangent remainder in (1). Thus even the tangent upper bound incurs a diverging loss if $n^2|d|/B\to\infty$. Inverse powers of a fixed *bottom* coefficient in Y31 alone do not provide that precision. These bounds concern separate raw integrals and do not obstruct a comparison performed directly at common $b$.

## 3. One reference suffices for boundedness at all larger fixed sizes

Fix $b$, let $p$ denote log partition per site on a rectangle and $p_j=F_b(j)/j^4$. For integers $2\le r<m\le n$ define $q=p(r,m,m,m)$, $g(x)=(1-r/x)^4$. Then
$$
 \boxed{\quad
  \Delta_b(n)\le 16n^4\frac{g(2n)-g(n)}{g(m)}(q-p_m)
        \le 16n^4\frac{g(2n)-g(n)}{g(m)}(p_r-p_m).
 \quad}                                                        \tag{3}
$$
For each direction the positive transfer power sum gives decreasing $p$ in the length and convex $p$ in the reciprocal length, by the perspective of log-sum-exp. For $m\le x\le y$, change the sides of the $x$ cube one by one to $y$. In each move, let $p_x^*,p_y^*,p_r^*$ denote pressure with only that side varied. The three-point convexity inequality and $p_r^*\le q$ imply
$$
 q-p_y^*\le \frac{1-r/y}{1-r/x}(q-p_x^*).
$$
Multiplying through the four moves gives $q-p_y\le g(y)(q-p_x)/g(x)$. Apply this first at $x=m,y=n$, then at $x=n,y=2n$, subtracting $q-p_n$ in the second step. This proves (3).

In particular if $m=2r$,
$$
 0\le\Delta_b(n)\le \big[(2n/r-1)^4-16(n/r-1)^4\big]\,\Delta_b(r).
$$
The loss is $65$ at $n=2r$ and asymptotic to $32(n/r)^3$. For $r<n<2r$, use $p_n-p_{2n}\le p_r-p_{4r}$ and the two bounds at $r,2r$. Any bounded reference doubling thus suffices for mesh-uniform control at every larger fixed physical size, with area growth. The reference need not be dyadic by (3). Sending $y$ to infinity also gives $p_m-p_\infty\le (1/g(m)-1)(q-p_m)$.

The area growth and constants in (3) are sharp for positive power sums on the domain of periods $\ell_i\ge r$. For integer $k\ge2$, take $Z(\ell)=k^{-\prod_i(\ell_i-r)}$. With three spectators fixed and $A$ the product of their shifted lengths, the transfer eigenvalue $k^{-A}$ has integer multiplicity $k^{rA}$. All inequalities in (3) are equalities. This example lacks Wilson locality and generally has a multiple Perron eigenvalue.

For the actual Wilson law, $m^4(q-p_m)=(m/r)\log z_m(r)-\log z_m(m)$ with Perron-normalized trace $z$. At $n=m$, $r/m\to0$, (3) gives $\Delta_b(m)\le(32+o(1))\log z_m(r)$. For example the [bare short-clock estimate (1)](WILSON_THERMAL_HALF.md#1-result-and-scope), if used as an analytic input at its cutoff $r$, gives $\widetilde O(m^3 b^{-3/2})$, still divergent as a bound on a fixed physical cube along logarithmic running. The proposed [physical area estimate E60](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/entropy/rounding.md) uses further sampling and comparison inputs. A small fixed defect such as $.24729$ needs new information on the finite part even after boundedness is granted.
