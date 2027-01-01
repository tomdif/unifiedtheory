# Placement of a small mean in the cubic Wilson interaction

27 December 2026 (New York) · Proof for review · [Taylor notation](WILSON_SMOOTHED_WILSON_HESSIAN.md#2-taylor-notation) · [Variance term](WILSON_RELATIVE_VARIANCE_CORRECTION.md)

## 1. Deterministic bounds

Use the [relative geometry](WILSON_RELATIVE_COULOMB_OPERATORS.md), $E(a)=\|a\|^2+m^2|a|_1^2$ for a list $a$ supported on $F$. Suppose the full list $L$ of free and boundary links has supremum at most $C M$ and supremum at most $2\epsilon$ at distance greater than $3N$ from the boundary. Put
$$
                \omega=\epsilon+M\sqrt{N/m}+M R/m=O(B^{-1/500}).
$$
For $T_3,T_4$ of [the Taylor expansion](WILSON_SMOOTHED_WILSON_HESSIAN.md#2-taylor-notation) we have
$$
 \boxed{\begin{aligned}
       |T_3[L,a,a]|&\le C\omega m^{-1}E(a),\\
       \|T_3[L,a,\cdot]\|_{C_\kappa}&\le C\omega\sqrt{E(a)},\\
       |T_4[L,L,a,a]|&\le C\omega^2 E(a).
 \end{aligned}}                                                       \tag{1}
$$
Here $\|q\|_{C_\kappa}^2=\langle q,C_\kappa q\rangle$ for the functional represented in free link coordinates. Neither $a$ nor $L$ needs to be divergence free. In particular $L$ may include a nonzero boundary extension of the posterior mean.

For a uniformly bounded list of offsets, any product of an entry of $L$ and a nearby entry of $a$ has site $\ell^2$ norm at most
$$
         C\epsilon\|a\|+C M\|{\bf1}_{E_{4N}}a\|
                                         \le C\omega\sqrt{E(a)}
$$
by [the relative trace estimate (8)](WILSON_RELATIVE_COULOMB_OPERATORS.md#3-finite-smoothing-and-spectral-tails), for sufficiently large $B$. This proves the quartic estimate by local finite incidence.

## 2. Moving a difference in the cubic term

Write $d$ for curl on all links of $\Omega$. The face cubic $S_3(X)$ is the sum of
$$
       (dX)_{ij}\cdot Q_{ij}(X),\qquad
       Q_{ij}(X)=\sum_{s<t}v_s\times v_t,\qquad
           v=(X_i,S_i X_j,-S_j X_i,-X_j).
$$
This follows by expanding the log of the face product through order two and using $1-\cos |\log P|$. Let $Q_{ij}(a,y)$ denote symmetric polarization, with $Q_{ij}(a,a)=Q_{ij}(a)$. In $T_3[L,a,y]$ the terms containing $d a$ or $d y$ already have differences on free lists. For the one with $d L$, first replace shifted values in $Q_{ij}(a,y)$ by the base values. The errors contain at least one retained difference, since only $S_j a_i,S_i a_j$ and the corresponding shifts of $y$ occur. Each term with one such difference is bounded by a product of a nearby $L$ entry, a retained difference of one free list and an entry of the other. Here $d L$ can be bounded by the local sum of absolute entries of $L$. Products with two differences cost at most $C M |a|_1 |y|_1$ after summation.

The base expression is $a_i\times y_j+y_i\times a_j$ since $Q_{ij}(a)$ at constant values equals $2 a_i\times a_j$. Use zero extensions and summation by parts in $d L$. No face outside $\Omega$ meets a free link, so the extension introduces no additional contributing face. The differences of the base products can be written using retained differences alone. Indeed for $\delta_\ell=1-S_\ell$ use
$$
  \delta_\ell(a_i\times y_j)
     =\delta_\ell a_i\times y_j+a_i\times\delta_\ell y_j
                                  -\delta_\ell a_i\times\delta_\ell y_j .
$$
When $\ell=i$ a deleted normal jump of $a_i$ would multiply $S_i y_j=0$ at that jump, and when $\ell=j$ the corresponding shifted $a_i$ vanishes. Thus use the relative difference in all three terms. This is also the polarization of [the boundary cross calculation](WILSON_RELATIVE_SPIN_SQUARE.md#1-relative-expansion).

Combining all terms yields
$$
       |T_3[L,a,y]|\le C\left(
          \omega\sqrt{E(a)}\,|y|_1+M |a|_1\|y\|+M |a|_1 |y|_1\right).  \tag{2}
$$
For $y=a$ use the improved estimate $C\omega\sqrt{E(a)}$ also for the other product of $L$ and $a$ in the middle term. Since $|a|_1\le m^{-1}\sqrt{E(a)}$ and $M/m\le\omega$, this proves the first line of (1). For the second line take the supremum in (2) over $y\in\mathcal H$ with $|y|_1^2+\kappa\|y\|^2\le1$. Then $\|y\|\le R$ and the result follows by the definition of $\omega$. This use of the quadratic form of $C_\kappa$ saves a factor $R$ on the undifferentiated slow list.

