# An area-independent bound on maximal correlation through 0.750

25 December 2026 AST · Proof for review · [Four-link inequalities](WILSON_UNEQUAL_LINKS.md) · [Arc calibration](WILSON_ARC_CALIBRATION.md) · [Route E Wave 96](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE96_TERMINAL_LEAN_AND_BSTAR.md)

## 1. Maximal correlation without support factors

Use the isotropic four-dimensional $SU(2)$ Wilson lattice, or independent plaquette coefficients $0\le b_p\le3/4$, on any torus of periods at least 16 or any finite free box. Suppose the midpoint time coordinates of all the links in two lists are separated by distance at least $s\ge0$, using cyclic distance on a torus. Allow arbitrary square-integrable functions $F,G$ of the respective lists. Then
$$
 \boxed{\displaystyle
    |\operatorname{Cov}(F,G)|\le
      \operatorname{sech}(0.2086\,s)
          \sqrt{\operatorname{Var} F\,\operatorname{Var} G}.}          \tag{1}
$$
Here one can choose any coordinate as time. This uses the local matrix certificate and analytical estimates in [the unequal-link proof](WILSON_UNEQUAL_LINKS.md). There is no dependence on either number of links, and there is no bound on the ratios of sup norms to standard deviations. The proof uses only positivity of a conjugated inverse. Taking its operator norm against the gradients would introduce both support factors.

In particular for the arc statistic (3) of [the arc calibration](WILSON_ARC_CALIBRATION.md),
$$
             h_b(s)\le\operatorname{sech}(0.2086\,s)
                         \le 2e^{-0.2086s}\qquad(0\le b\le0.750).   \tag{2}
$$
Thus the first crossing at $1/2$ is strictly above $0.750$ for every $D\ge7$, $2D\le N$, with every period at least 16, including on the rectangular version. This removes the polynomial-volume condition for this conclusion in §3.3 of Route E's Wave 96. It avoids the rare-state issue of §3.2 there by using a bound on the link heat bath. It does not give this maximal correlation estimate from the transfer gap alone.

## 2. A weighted inverse lemma

Let $\mathcal K=\bigoplus_i\mathcal K_i$ be a finite orthogonal sum of real Hilbert spaces, $d:\mathcal H\to\mathcal K$ bounded, $A$ bounded self-adjoint and strictly positive with bounded inverse. Suppose
$$
                            d^*A^{-1}d=I                           \tag{3}
$$
on $\mathcal H$. For real weights $w_i$ put $W=\operatorname{diag}(e^{w_i})$ on the blocks. Assume $\operatorname{Re}(W A W^{-1})\ge0$, where $\operatorname{Re}$ means the symmetric part. If $df$ lives on blocks of weight $u$ and $dg$ on blocks of weight $v$, then
$$
        \cosh(u-v)\,|\langle f,g\rangle|\le\|f\|\|g\| .              \tag{4}
$$

Indeed $B=WAW^{-1}$ is invertible, and
$\langle y,B^{-1}y\rangle=\langle Bx,x\rangle\ge0$ for $x=B^{-1}y$. On the two vectors $df,dg$ the symmetric part of $B^{-1}$ has quadratic form represented by
$$
     \begin{pmatrix}
           \|f\|^2 & \cosh(u-v)\langle f,g\rangle\\
           \cosh(u-v)\langle f,g\rangle & \|g\|^2
     \end{pmatrix}.
$$
For example $\langle df,B^{-1}dg\rangle=e^{u-v}\langle df,A^{-1}dg\rangle$. The diagonal uses (3) exactly. Nonnegative determinant gives (4). The argument works for complex Hilbert spaces as well by taking Hermitian parts. More generally the matrix of inner products multiplied entrywise by the corresponding coshes is positive semidefinite for any number of vectors, each living on one weight level after applying $d$.

## 3. Applying the lemma

Take $\mathcal H$ to be the centered $L^2$ space, $Q_i$ the residual of resampling link $i$ by its conditional distribution, $dF=(Q_iF)_i$, $\mathcal K_i=\operatorname{ran}Q_i$ and $A=dd^*+D^*D$ as in [§2 of the local proof](WILSON_UNEQUAL_LINKS.md#2-a-local-inequality-with-four-different-coefficients). We use
$$
    A\ge\Gamma I,\qquad
        \Gamma=6(0.880)-5-0.684(0.391653721)=0.012108854836 .
$$
Also $Dd=0$, so $A d=d(d^*d)$. Since $H=d^*d$ has the same gap lower bound on the centered functions, $A^{-1}d=d H^{-1}$, giving (3). On noncofacial pairs the off-diagonal blocks of $A$ vanish. On cofacial pairs their norms are at most $C_*=0.185$, the conditional two-link angle bound of that proof. Indeed in the pairing of two components the intersection projection subtracted by $D^*D$ removes exactly their common range, leaving the conditional angle. This is the [four-link weighted calculation](WILSON_FOUR_LINKS.md#4-summation-and-a-direct-decay-estimate).

For a time midpoint $t_i$ let $w_i=m\min(s,\operatorname{dist}(t_i,\mathcal T_F))$, with $\mathcal T_F$ all midpoints from the first list projected to the time coordinate. Empty lists are trivial. The coordinates in $dF$ outside this list are zero, so $W dF=dF$ and $W dG=e^{ms} dG$ after centering. The change in the symmetric part of $A$ at block $ij$ is $(\cosh(w_i-w_j)-1)A_{ij}$. A row on a time link has at most twelve neighbors at time difference $1/2$ and the others at zero. A spatial link has at most four at $1/2$ and two at 1. The norm cost by block row sums is thus at most
$$
   C_* \max\{12(\cosh(m/2)-1),\
                        4(\cosh(m/2)-1)+2(\cosh m-1)\}.
$$
At $m=0.2086$ this is below $0.012108008<\Gamma$. For instance in each cosh series keep powers through 10 and bound the remainder by twice the degree-12 term, since subsequent ratios are below $1/2$. The symmetric part is positive and (4) proves (1). Free boxes follow by adjoining independent spectator links of zero plaquette coefficient as in the original proof.

The link midpoints of the two closed arcs have separation at least the smaller gap. Thus (2) follows, and $\cosh(7\cdot0.2086)>2$ gives the crossing claim by continuity. For compatible infinite-volume limits the inequality passes first on continuous cylindrical functions, then in $L^2$ by density even for entire infinite separated lists.

A useful scope distinction is that this argument cannot replace the four-link input by a bare lower bound on transfer energies. The weighted inverse lemma concerns a local operator acting on link components, including the components away from the gradient range. There is no derivation here of an appropriate family of such operators on the refining trajectory.


## 4. Checks

[The replay](scripts/wilson_arc_weight.py) uses rational arithmetic for both row costs and the crossing, with more than $847\cdot10^{-9}$ margin in the row budget. It independently constructs the gradients and intersection projections on twelve finite Ising rings with and without fields. The numerical checks compare the whole conjugated quadratic form on two lists with the block formula, including all their singular values, in 76 cases. They also exercise the many-weight version. The [record](data/wilson_arc_weight.json) concerns these calculations only. Reproduce it from this directory with

~~~sh
python3 -B scripts/wilson_arc_weight.py
~~~

[The Lean file](UnifiedTheory/Audit/WilsonArcWeight.lean) and [axiom checks](scripts/CheckWilsonArcWeight.lean) cover 13 implications including inverse positivity, the two-vector argument and rational row bounds given the elementary series majorants. The Wilson disintegration and earlier local estimates are external to this file.
