# Signed rows in a Coulomb section of side $o(\sqrt b)$ by a power

29 December 2026 · Derivation for review · [Overview](WILSON_SUBLINEAR_WINDOW.md) · [Cubic terms](WILSON_REORDERED_CUBIC.md)

## 1. Setup

Use probability Haar on the links of the isotropic four-dimensional $SU(2)$ Wilson lattice with action $b\sum_f(1-\operatorname{Re}U_f)$ in unit quaternions. A periodic rectangle has even periods at least $C_*L\log(2b)$, with the constant allowed to depend on the fixed number and sizes of enlargements used below. Alternatively use an infinite-lattice periodic Gibbs state as in [the bulk argument](WILSON_BULK_MIDPOINT.md#4-inputs-for-the-local-estimates). Fix $0<\sigma<1/4$ and put
$$
 B=\sqrt b,\quad g=1/B,\qquad c\sqrt B\le L\le C B^{1-\sigma},
 \quad x=gL,\quad \ell=\log(2B).                                  \tag{1}
$$
Patches are open cubes with sides comparable to $L$. Definite radii inside the argument can be arbitrarily small fixed fractions of $L$. Constants may depend on those fractions, $\sigma$ and the moment orders. Allow finitely many larger cubes still of side $O(L)$. We write $\lesssim_\ell$ for a bound up to $C\ell^C$ with fixed exponents, and $O_{p,\ell}$ for such a bound in $L^p$. All uses of $O_p$ concern each fixed $1\le p<\infty$ with **no** logarithmic allowance. In estimates involving input norms of order $q$ take a sufficiently large fixed $q\ge p$ depending only on $p$ and the finite calculation. An increase of $q$ always means an increase by a fixed amount or factor independent of $b$ and volume.

Use a Coulomb frame $r_y$ on $P$, rooted at any vertex $o$. At a link use the frame at the tail, on a face the base. Denote the scaled representative logs by $a_l$ and the scaled imaginary parts of faces by $F_i$, in this frame. The open gradient is $D_0$, the curl $d$ and
$$
 J=(D_0^*D_0)^\dagger D_0^*,\qquad P_1=I-D_0J,\qquad
 T=d^*\Delta_2^{-1},\qquad P_1 a=Td a=a.
$$
The derivative $D_e$ multiplies a raw link on the left with speed $g$. The adjoint for the probability law is $\delta=D^*$. The color bracket is $[u,v]=2u\times v$.

Here are the chart inputs and why the size change is admissible.

* The [patch construction](WILSON_COULOMB_PATCH_MOMENTS.md) gives $a_l,F_i=O_p(1)$ even at the walls. Use a small fixed cutoff exponent $\epsilon<\sigma/20$ in place of $1/1000$ if necessary. Indeed the initial counting fourth norm needs $L\le C B$, and in §§3–6 every smallness requirement for constructing the gauges and absorbing the errors is implied by $g L B^{2\epsilon}\ell^C=o(1)$ for fixed $C$. The choice of the final higher counting norms can depend on $\epsilon$. Use the argument for individual moments, without invoking a joint limit. The periodic times for midpoint comparisons include all the required margins.
* Smooth nested cutoffs as in [the local score calculation](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives) can be included throughout. Their exceptional probabilities and derivative costs in fixed moments are smaller than every inverse power, by the same construction on successively enlarged sup bounds. All numbers of cells, inverse scale factors and chart bounds are polynomial in $B$. The differentiated equations use the same inverse, bounded by contraction since $gLB^\epsilon=o(1)$. This also gives polynomial bounds for the fixed number of further derivatives needed. We display formulas inside the charts, inserting a larger cutoff equal to one on the support of the smaller when testing a formula under an adjoint.
* Write $K_j(y,z)=(1+|y-z|_\infty)^{-j}$ at cell bases. The kernels of $J,T$ are bounded by $C K_3$ and $P_1$ by $C K_4$, including at walls. The [rooted derivative estimates (2)](WILSON_COULOMB_FORCE_SQUARE.md#2-local-estimates-and-the-initial-error) hold with $\log(2R)$ replaced by $\ell$. This follows from the unrooted equations in [the score calculation](WILSON_LOCAL_ACTION_SCORE.md#1-lift-and-derivatives) with the same contraction above and subtraction of the constant generator at $o$. The [first-order expansion (2)–(4)](WILSON_SECOND_FORCE_TAIL.md#2-linear-part-of-the-derivative-error) uses only these estimates, local Taylor expansion and $K_3*K_3\le C K_2$, $K_4*K_2\le C\ell K_2$. Use that expansion through the pointwise divergence formula (4), leaving its final weighted sum to be estimated anew.
* For $s_0$ a sufficiently small dyadic fraction of $\sqrt B$ up to factors of two, at points with the required margin we have
$$
 u\cdot F_i=\delta(\beta_{i,s_0} r^{-1}u)+O_p(g),\qquad
 |\beta_{i,s}(e)|\le C K_3(i,e),\quad |d\beta_{i,s}(j)|\le C K_4(i,j). \tag{2}
$$
Here $\beta_{i,s}=d^* G_s(\cdot-i)$ on the indicated orientation using the compact Green kernel, and $u$ is a color unit. To apply [the short stencil proof](WILSON_COULOMB_FORCE_SQUARE.md) in this frame all the summations for the main and subsidiary short rows are over $O(s_0)$ stencils. Root kernels summed there cost at most $C s_0$ for $K_3$ and a bounded amount for their products with another $K_3$ or $K_2$, regardless of the root. The total derivative sum for $F_j$ over the patch is still bounded since $gL=O(1)$. The shorter transported bound uses paths of length $O(s_0)$, and $\ell=O(\log(2s_0))$. This gives (2) before any larger-scale conclusion. All fields measured in different roots are related by a common rotation, so magnitudes of scalar-coefficient sums are unchanged.

## 2. Three quantities to be estimated

For a box of radius $r$ on any of the available cell grids, a test is a deterministic real row supported in that box with individual absolute values at most $r^{-4}$. No difference bound or boundary margin is imposed. Use $1\le r\le C L$ through the patch diameter and any types and bounded shifts in a fixed finite list. Constants in the radius and row size are harmless by rescaling and covering. Define
$$
 \begin{aligned}
  F_p(P)&=\sup_{r,w}r^2\left\|\sum_i w_i F_i\right\|_p,\\
  A_p(P)&=\sup_{r,w}r\left\|\sum_l w_l a_l\right\|_p,\\
  Q_p(P)&=\sup_{r,w,j}r\left\|\sum_l w_l\, a_l\times a_{j(l)}\right\|_p.
 \end{aligned}                                                     \tag{3}
$$
The second link in the last line is at any bounded offset needed in a face product. Dropping terms from a deterministic index set is allowed. On the exceptional events use the cutoff convention of §1. Each quantity is at most $C_p L^2$ by the individual moments. The supremum is **outside** the probability norm. In particular none of the rows may be chosen from a sample.

From the open inverse alone,
$$
         A_p(P)\le C_p\left(1+F_p(P)+x\ell Q_p(P)\right).          \tag{4}
$$
Indeed $da=F+g Q_{\rm loc}(a,a)+O_p(g^2)$, with the indicated quadratic a sum of local cross products by taking the imaginary part of a plaquette product. In $a(w)=wT da$ the absolute kernel about the test center $z$ satisfies
$$
                  |(w T)_i|\le C(r+|i-z|_\infty)^{-3}.
$$
This uses the $O(r)$ sum of $K_3$ near the center and its pointwise bound beyond. On the inner ball and then dyadic annuli through $C L$, with radii $t\ge r$, this is $O(t)$ times a test. Hence the norm is bounded by
$$
    C_p\sum_t\left(F_p(P)/t+g Q_p(P)+g^2 t\right).
$$
Multiply by $r$ and use $g^2 L^2=O(1)$.

## 3. Keeping one link sum signed

Write $A_p=A_p(P)$ here. For deterministic scalar coefficients we have
$$
\begin{aligned}
 |v_i|&\le K_3(f,i)
 &\Longrightarrow\quad
 \left\|\sum_i v_i a_i\right\|_p&\le C\ell A_p,\\
 |v_i|&\le K_3(f,i)K_3(i,j)
 &\Longrightarrow\quad
 \left\|\sum_i v_i a_i\right\|_p&\le C\ell A_p K_3(f,j),\\
 |v_i|&\le K_2(f,i)K_3(i,j)
 &\Longrightarrow\quad
 \left\|\sum_i v_i a_i\right\|_p&\le C\ell A_p K_2(f,j).
\end{aligned}                                                       \tag{5}
$$
For the first line the dyadic estimate at radius $t$ is $C A_p$ per shell. In the second line at least one factor is at most $C K_3(f,j)$, so partition according to which is smaller and use the first line. For the third, put $d=1+|f-j|_\infty$. Within distance $d/2$ of $f$ the second factor is at most $C d^{-3}$ for $d\ge4$ and the $K_2$ row costs $C d A_p$ by the dyadic sum. On the complement the first factor is at most $C d^{-2}$. Bounded $d$ is immediate. In the first line $a_i$ can also be replaced by $F_i$ at cost $C(\ell A_p+x)$, using $F_i=(da)_i+O_p(g)$. Bounded shifts and finite type multiplicities are understood in each statement.

These formulas are deterministic estimates **on the coefficients** followed by a bound in probability norm for the signed sum. Taking absolute values of the fields inside the sum would change the second kernel on the right from $K_3$ to $K_2$. That lost power is needed for the double sum in [the next argument](WILSON_REORDERED_CUBIC.md).

