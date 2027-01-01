# The spin cell problem and the divergence penalty

27 December 2026 · Proof for review · [Spin expansion](WILSON_SPIN_EXPANSION.md) · [Explicit coefficients](WILSON_SPIN_COEFFICIENTS.md) · [Passage to the limit](WILSON_CORRECTOR_FORM_LIMIT.md)

## 1. Fields linear in the limiting Gaussian

This calculation is on the stationary Gaussian edge law $\mathcal X$ and $\mathcal Z=d_1\mathcal X$ of [the transverse approximation](WILSON_TRANSVERSE_APPROXIMATION.md#1-the-limiting-field-and-the-local-approximation). All limiting coefficients are obtained by substituting $\mathcal X,\mathcal Z$ for $X,Z$ in [the lattice formulas §2](WILSON_SPIN_EXPANSION.md#2-coefficients). Use mean inner product, the expected Euclidean pairing at one site summed over all labels, and mean-square norm in this calculation. Write $\bar C(v)=\mathbb E C(v)$ for a constant list $v$ of $d$ color vectors.

Consider the space of centered linear fields, the mean-square closure of finite linear filters of $\mathcal X$. All translations act unitarily. Fourier identities are verified on filters by integrating their symbols against the spectral matrix $S_d$ for each color, then by completion. In particular all bounded matrix multipliers used below on **output labels** act by continuous extension or pointwise approximation on that spectral space. There is no atom at zero frequency.

Use $\delta_\ell=1-S_\ell$ with symbol $-g_\ell$, where $S_\ell$ translates forward and $g_\ell=e^{ip_\ell}-1$. For arrays $Y_{\ell i}$ define
$$
   (\delta^*Y)_i=\sum_\ell\delta_\ell^*Y_{\ell i},\qquad
                  J Y=-\sum_i S_i^* Y_{ii}.
$$
If $Y=\delta z$, then $JY=\sum_i\delta_i^*z_i$. With $w=\sum |g_i|^2$, let $P$ be the orthogonal projection onto the closed range of $\delta$, acting on the first label $\ell$ by $gg^*/w$ and leaving $i$ and colors alone. Then
$$
                     J P J^*=I,\qquad \|P J^* v'\|=\|v'\|             \tag{1}
$$
for centered linear site fields $v'$ of a single color vector. Indeed $J\delta$ on the $i$ label has row symbol $-g^*$, whose squared length is $w$, and $P=\delta\delta^*/w$ away from zero. These identities also hold on ordinary square-summable arrays on the infinite lattice.

There are local finite filter approximations
$$
            P_k=\delta L_k(\Delta)\delta^*,\qquad
            L_k(t)=\tfrac1{16}\sum_{s=0}^{k-1}(1-t/16)^s .
$$
Their symbols are $p_k(w)P$, $p_k=1-(1-w/16)^k$, so $P_k\to P$ strongly on the centered linear fields by dominated convergence. Similarly
$$
           I-P=\lim_{k\to\infty} d_1^* L_k(\Delta)d_1               \tag{2}
$$
on these fields, with curl on the first label. These approximations are essential when $w^{-1}\delta^*Y$ alone has divergent variance.

## 2. Completing the square

The field $Wv=(\mathcal A+B^0+B^1)v$ in the expansion has two labels, and $R v$ has one color vector as value. Put
$$
       U v=P W v,\qquad r v=R v-J U v,\qquad
                     V v=P J^* r v .
$$
All are maps linear in $v$, with centered linear random coefficients. Define
$$
 M_1(v)=\bar C(v)-\|U v\|^2,\qquad
     M_\tau(v)=M_1(v)+(1-\tau^{-1})\|r v\|^2
                                 \quad (1\le\tau\le\infty).           \tag{3}
$$
Use $\infty^{-1}=0$. Then for finite $\tau$, $M_\tau(v)$ is the minimum over $Y=P Y$ of
$$
      \|Y\|^2+2\langle Y,Wv\rangle+\bar C(v)
                              +(\tau-1)\|JY+Rv\|^2 .                 \tag{4}
$$
At infinity take the minimum with $JY+R v=0$, omitting the penalty. In particular
$$
             Y_\tau(v)=-U v-(1-\tau^{-1}) V v                        \tag{5}
$$
is the minimizing correction in the closed range.

In fact put $Z'=Y+U v$, $\alpha=1-\tau^{-1}$. Then (4) equals $M_1(v)+\|Z'\|^2+(\tau-1)\|J Z'+r v\|^2$. The part added to $M_1$ equals
$$
         \|Z'+\alpha Vv\|^2+
                (\tau-1)\|J(Z'+\alpha Vv)\|^2+\alpha\|r v\|^2
$$
by (1), using $\langle Z',Vv\rangle=\langle JZ',r v\rangle$. This proves the finite assertion. On $J Z'=-r v$, the least norm is attained by $Z'=-V v$, since $\ker J$ in the gradient range is orthogonal to $P J^* r v$. This gives the infinite case exactly.

## 3. Local trial functions

For every fixed $\tau$, including infinity, define
$$
 \begin{aligned}
     U_k&=P_k W,\qquad r_k=R-J U_k,\qquad V_k=P_k J^* r_k,\\
     l_k&=-L_k(\Delta)\delta^*(W+\alpha J^* r_k).
 \end{aligned}
$$
Here filters applied to coefficients act with $v$ held constant. Then $\delta l_k=-U_k-\alpha V_k$ tends in mean square to $Y_\tau$ by (1)–(2) and uniform boundedness of the approximants. In particular $J\delta l_k+R\to0$ at $\tau=\infty$. All $l_k$ are finite-range fields for fixed $k$. The trial on an actual sample will add $h\,l_k v$ to a smoothly varying list $v$, using the empirical rather than the Gaussian inputs. Its value cost goes to zero at fixed $k$. For exact horizontality a correction of the remaining divergence is needed. Simply interchanging the infinite-penalty and small-mesh limits would not justify that step.
