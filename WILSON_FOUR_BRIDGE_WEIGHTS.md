# Four transition kernels and a double commutator

29 December 2026 · Exact finite Wilson identities · [Physical test](WILSON_MIDDLE_CUT_PAIRS.md) · [Three-state checks](WILSON_BRIDGE_HALF_OBSTRUCTION.md) · [Replay](scripts/wilson_middle_cut_checks.py) · [Finite Lean deductions](UnifiedTheory/Audit/WilsonMiddleCutBounds.lean)

## 1. The periodic density, including the interchange of the two copies

Take a finite periodic Wilson lattice with even temporal period $m$ and write $T$ for the symmetric one-tick kernel on complete spatial cuts. Split spatial weights equally at its ends and integrate the temporal links. Strict positivity and symmetry hold directly in this representation. Its trace at $m$ is $Z$. Use product Haar on cut spaces. For a positive integer $n<m/4$ write $X,Z'$ for the two pairs of spatial cuts at ticks $-n,n$ and their antipodes, $Y$ for the pair at tick zero and its antipode. Set
$$
       K=T^n\otimes T^n,\quad J=K^2,\quad S(x_1,x_2)=(x_2,x_1),
       \qquad R(x,z)=(T^{m/2-2n}\otimes T^{m/2-2n})(x,Sz).
$$
All kernels use the same convention for powers. The joint density of $X,Y,Z'$ is
$$
                   Z^{-1}K(x,y)K(y,z)R(x,z).                       \tag{1}
$$
The two long intervals join the end of each short bridge to the beginning of the **other** one, giving $S$. Multiplying the eight constituent kernels and integrating recovers the original ring. The positive symmetric function
$$
                         W(x,z)=R(x,z)/J(x,z)
$$
uses pointwise division. It need not be bounded uniformly in the lattice parameters.

Let $Y'$ be an independent replica of $Y$ given $X,Z'$. Use the unnormalized measure
$$
        d\Gamma=Z^{-1}K(x,y)K(y,z)K(z,w)K(w,x)\,dx\,dy\,dz\,dw .
$$
Thus $d\Pr(X,Y,Z',Y')=W(x,z)d\Gamma$. For any bounded complex pair reading $v$, use
$$
        D=\tfrac12\mathbb E|v(Y)-v(Y')|^2,\qquad
        B=\tfrac12\mathbb E|v(X)-v(Z')|^2 .
$$
They are the two [costs (1)](WILSON_MIDDLE_CUT_PAIRS.md#1-a-physical-test-with-three-observations) for $k=1$, $n=hD_{\rm mesh}$, when used on the physical family. Cyclic permutation in $\Gamma$ gives
$$
 \boxed{\displaystyle
      D-r B=\frac12\int |v(x)-v(z)|^2
                               [W(y,w)-r W(x,z)]\,d\Gamma .}       \tag{2}
$$
The two squared differences thus use exactly the same four kernels and differ just in the choice of diagonal for the external weight.

In particular any pointwise estimate $W(y,w)\ge r W(x,z)$, $r>1/2$, would suffice. Such an estimate is very strong. The precise required comparison may instead be made under the law with density proportional to $|v(x)-v(z)|^2W(x,z)$, for $B>0$. For instance at any $\lambda>1/2$ one may discard the part with $W(y,w)<\lambda W(x,z)$ if its fraction is uniformly at most $\eta$ with $\lambda(1-\eta)>1/2$, up to an absolute $o(1)$ error in the unnormalized integral. A typicality statement only for the original unweighted law would not give a relative error of this kind when $B$ is small.

## 2. A sign in the actual kernel

For a kernel $H$ write $\|H\|_W^2=Z^{-1}\int W(x,z)|H(x,z)|^2 dx\,dz$ and let $M_v$ denote multiplication. The conditional mean of $v(Y)$ is the pointwise quotient $(K M_v K)(x,z)/J(x,z)$. Subtracting the predictor $a(x)+a(z)$ consequently gives the exact squared cost of prediction
$$
    \mathbb E|v(Y)-a(X)-a(Z')|^2
       =D+\|K M_v K-M_a J-JM_a\|_W^2 .                             \tag{3}
$$
With $a=v/2$ the kernel in this norm is $-[K,[K,M_v]]/2$. With $C_0=\mathbb E|v(Y)|^2$, $C_n=\Re\mathbb E[\overline{v(X)}v(Y)]$, $C_{2n}=\Re\mathbb E[\overline{v(X)}v(Z')]$, stationarity yields
$$
 \boxed{\displaystyle
    D-\tfrac12 B=C_0-2C_n+C_{2n}
                       -\tfrac14\|[K,[K,M_v]]\|_W^2 .}             \tag{4}
$$
Indeed the error squared about $(v(X)+v(Z'))/2$ is $3C_0/2-2C_n+C_{2n}/2$ and $B=C_0-C_{2n}$. Both (2) and (4) use the original Wilson integrals with their finite periodic normalizations. For bounded local predictions the first three terms on the right of (4) tend together to $\int(1-e^{-hE})^2d\nu(E)$ by the [pair translation law](WILSON_MIDDLE_CUT_PAIRS.md#2-upper-bound-on-the-resampling-cost).

The norm term admits an exact further split. For the additive error with the norm cap in [the two-readings argument](WILSON_BRIDGE_COEFFICIENT_LIMIT.md#1-an-endpoint-restriction), let
$$
               L=D^{\rm add}-D\ge0.
$$
By reflection any two competitors can be averaged to the same function $a$ without increasing cost. Equation (3) shows that $L$ is the infimum of the squared kernel norm there over the cap. Therefore for bounded local predictions with limiting measure $\nu$,
$$
 \tfrac14\|[K,[K,M_v]]\|_W^2-L
       \longrightarrow
       \int\frac{(1-e^{-hE})^4}{2(1+e^{-2hE})}\,d\nu(E).            \tag{5}
$$
To see this, subtract the limit of $D^{\rm add}$ from the straight prediction cost. Equivalently use
$3/2-2y+y^2/2-(1-y^2)/(1+y^2)=(1-y)^4/(2(1+y^2))$.
The additive improvement is fourth order near zero energy. The remaining nonnegative part $L$ may have a linear cost as the [finite example](WILSON_BRIDGE_HALF_OBSTRUCTION.md) demonstrates.

## 3. How a smaller part of the field can enter

The pointwise comparison after (2) is unstable to adjoining independent systems. For $T=T_1\otimes T_2$ on disjoint spaces, all four-kernel measures and both weights factor after grouping coordinates. A reading using only system 1 has unchanged $B,D$ since the integral of either diagonal weight in system 2 is one. But the minimum ratio for the pointwise comparison is multiplied by $\min W_2/\max W_2$ for every added copy on compact cut spaces.

One can integrate out even dependent spectators as follows. First suppose $v(x)$ depends only on a record $a(x)$. Push the two endpoint measures $W(x,z)d\Gamma$ and $W(y,w)d\Gamma$ to $(a(x),a(z))$. Their density ratio in that order of **denominator then numerator** equals the conditional mean of $W(y,w)/W(x,z)$ under the first law given those two records. Testing (2) uses just this averaged ratio. More generally $v$ itself is an admissible record, so the reduction works even for nonlocal predictions. No estimate that these smaller density ratios clear the required threshold is asserted here.
