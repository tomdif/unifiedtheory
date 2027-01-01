# A necessary inequality for even-star updates of any finite size

22 December 2026 · [Wave 12 geometry](mass_gap_swarm_20261221/route_b_affinity/WAVE12_NONABELIAN_BUFFER_CHASM.md) · [Wave 13 block experiment](mass_gap_swarm_20261221/route_f_formal_comp/wave13_2star_and_o2_lab.py) · [Exact single-star tests](WILSON_STAR_OBSTRUCTION.md)

## 1. Statement

Consider isotropic four-dimensional $SU(2)$ Wilson weight $\exp(b\sum_p\operatorname{Tr}(U_p)/2)$, $b>0$. Orient every link from odd to even. At an even vertex the eight incident links $U_i$ give 24 unit quaternions $X_{ij}=U_i\bar U_j$ for different unsigned axes. Use one orientation per pair. Every plaquette contributes the inner product of the pairs at its two even corners when oriented to join the same odd endpoints.

Choose **any** nonempty finite set of even sites in $\mathbb Z^4$. Update all its stars conditional on the exterior. A cut plaquette has one even corner inside. Measure input by the sum of squared chords of its exterior pairs over cut plaquettes, followed by a square root. Use $W_2$ on the output with either of two costs, each a square root of a sum of squared pair chords.

| Pairs charged on output | $R$ | A sufficient range for impossibility of contraction |
|---|---:|---:|
| All updated pairs | $7/24$ | $b\ge 3.551$ |
| Only the inside pairs of cut plaquettes | $1/3$ | $b\ge 4.261$ |

The second row is the disjoint boundary metric used in the Wave 13 multi-star experiment. Let $A$ bound the local Lipschitz ratio uniformly over actual exterior configurations and smooth input paths. Then for $0<\xi<2$,
$$
   \boxed{\displaystyle R A^2\ \ge\
   \frac{2\xi-\xi^2-\xi^2(4-\xi)^2/b^2}{1+2\xi-\xi^2}.}                       \tag{1}
$$
Use $\xi=9/20$ and $547/1000$ respectively in the table. In particular $\xi=1$ gives $\liminf A\ge 1/\sqrt{2R}$, even along **growing** finite blocks. The same local obstruction applies to intrinsic length metrics. It also applies on tori large enough for the block and its immediate surroundings to embed without identifications.

The result concerns a specific sufficient method for a mass gap. It does not address overlapping updates that charge only **internal** plaquette outputs, costs including all exterior pairs, estimates averaged over the Wilson exterior, or the gap itself.

## 2. Six independent inputs at an exposed spoke

Take an updated vertex $v$ maximal in lexicographic order. Write $p=+e_1$, $j=+e_2$. The six faces with steps $p,k$ for $k=\pm e_2,\pm e_3,\pm e_4$ are cut. The links joining $v+p$ to the six exterior even vertices $v+p+k$ vary the corresponding exterior pairs $w_k$ independently, without changing any other input. Indeed the only updated even neighbor of $v+p$ is $v$. Conditional probabilities drop all terms with no updated link. The input metric on these six parameters is precisely the product chord metric.

Fix all other inputs arbitrarily. Put $X=X_{pj}$, $w=w_j$ and $W=(w_k)_k$. Write $\mu_W$ for the update and $\mathbb E$ for the average over independent probability Haar inputs $W$, including $\mu_W$ when a random output occurs. The only terms involving $U_p$ are $b\sum_k w_k\cdot X_{pk}$. Left multiplication of all $w_k$ by the same quaternion $g$ therefore rotates $X$ to $gX$ by changing $U_p$ alone. In particular $m(W)=\mu_W X$ has $\mathbb E m=0$.

Projection onto $X$ has Lipschitz constant at most $\sqrt R$. Indeed for two output samples $U,V$ write $Q_i=\bar U_i V_i$. The distance between their $ij$ pairs is $|Q_i-Q_j|$. On the full graph $K_{2,2,2,2}$ with unit conductances the Laplacian pseudoinverse is
$$
     L^+=(I-J/8)/8+(I-O)/48 ,
$$
where $J$ is all ones and $O$ exchanges opposite spokes. This follows by splitting into constants, axis differences and opposite differences. Applying Cauchy in the graph energy gives resistance $(e_p-e_j)^T L^+(e_p-e_j)=7/24$. For cut outputs there is a direct edge $pj$ and four disjoint two-edge paths through $\pm e_3,\pm e_4$, all cut by lexicographic maximality. These give conductance at least $1+4/2=3$.

## 3. Conditional moments and two divergence identities

Set $c^2=RA^2$. For any smooth scalar function $f$ on the unit sphere and unit input tangent $h$,
$$
   |D_h\mu_W f(X)|^2\le c^2\mu_W|\nabla_{S^3} f(X)|^2.                     \tag{2}
$$
To see this, couple two nearby updates. The linear Taylor term is bounded by Cauchy, and the integrated remainder is of order the squared transport distance. The normal component of a chord based at $X$ is quadratic in its length. Divide by input speed times the parameter increment and take the limit. Finite integrals with smooth positive Gibbs density ensure differentiability.

Apply (2) to all linear tests. As matrices on $\mathbb R^4$,
$$
 Dm(Dm)^T\preceq c^2(I-\mu_W XX^T).
$$
The trace is at most $3c^2$. On a unit three-sphere the first nonconstant harmonic has eigenvalue three, since harmonics of degree $l$ have eigenvalue $l(l+2)$. Products give the same first eigenvalue on the six-fold product. Hence
$$
 u=\mathbb E|m|^2\le c^2,\qquad
 K=\mu_W(XX^T)-mm^T,\qquad q=\mathbb E\operatorname{tr} K=1-u.                \tag{3}
$$
With $P=I-ww^T$, set $t=\mathbb E\operatorname{tr}(PK)$, $r=\mathbb E w^T K w=q-t$ and $p_0=\mathbb E(w\cdot m)$. In the $w$ factor the Gibbs derivative is $D_hm=bKh$ for $h\perp w$. Integrating the divergence of $Pm$ over this sphere gives
$$
                         bt=3p_0 .                                        \tag{4}
$$
Integrate next the divergence of $PKw$. For an orthonormal tangent basis $e_1,e_2,e_3$ at $w$, differentiation of $P$ contributes $-3w^TKw$ and differentiation of the final $w$ contributes $\operatorname{tr}(PK)$. Thus
$$
   \mathbb E\sum_i e_i^T(D_{e_i}K)w=3r-t=3q-4t .                           \tag{5}
$$

## 4. A quadratic test cancels the unknown transverse variance

At each evaluation freeze $m,w,e_i$. Use (2) with $h=e_i$ and
$$
       f_i(X)=((X-m)\cdot w+\lambda)((X-m)\cdot e_i).
$$
The derivative of the expectation is $e_i^T(D_{e_i}K)w+\lambda e_i^T(D_{e_i}m)$. The centering terms differentiate correctly because $\mu_W(X-m)=0$. The sum of the mean squared **ambient** gradients is $3r+t+3\lambda^2$. Projection onto the tangent plane can only reduce this. By (4), (5), Cauchy and Young's inequality,
$$
  3q-4t+3\lambda p_0
  \le \sqrt{3c^2(3q-2t+3\lambda^2)}
  \le \frac{3c^2}{2\xi}+\frac{\xi}{2}(3q-2t+3\lambda^2).
$$
Taking $\lambda=(4-\xi)/b$ cancels the terms in $t$, leaving
$$
  (2\xi-\xi^2)(1-c^2)\le(2\xi-\xi^2)q\le c^2+\xi^2(4-\xi)^2/b^2.
$$
This proves (1). The Haar average is only a way of testing a uniform hypothesis on realizable inputs. The exterior in the actual lattice need have no independence property.

