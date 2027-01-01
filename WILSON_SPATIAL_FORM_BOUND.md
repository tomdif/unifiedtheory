# A three-dimensional signed potential estimate with a rare error

27 December 2026 · Proof for review · [Two-dimensional argument](WILSON_RANDOM_PLANE_FORMS.md) · [Use on the Wilson law](WILSON_SPECTATOR_DETOURS.md)

## 1. Statement

Use the [conditional sub-Gaussian assumption and matrix conventions](WILSON_RANDOM_PLANE_FORMS.md#1-a-form-inequality-for-all-test-vectors-at-once) on a **three-dimensional** periodic rectangle. Thus the orthogonal connection $R$ and all the real symmetric matrices $M_{xi}$ of norm at most one are determined by $\mathcal Z$, the potential is $V_x=\sum_{i=1}^k M_{xi} F_{xi}$ on $\mathbb R^d$, $|F_x|\le1$, and for all lists of real coefficients
$$
  \mathbb E[e^{\langle a,F\rangle}\mid\mathcal Z]
                  \le e^{C_0|a|^2/(2b)} .
$$
Write $\mathcal D_R$ for the nearest-neighbor difference form. For $0<\epsilon\le1$ and any integer $1\le L\le c\epsilon\sqrt b$ at most the shortest side, there are indicators $J_x$ such that
$$
 \boxed{\begin{aligned}
       \left|\sum_x f(x)^t V_x f(x)\right|
          &\le \epsilon\big(\mathcal D_R(f)+L^{-2}\|f\|^2\big)
                                      +C\sum_x J_x |f(x)|^2,\\
   \Pr(J_x=1\mid\mathcal Z)&\le \exp(-c\epsilon^2 b/L) .
 \end{aligned}}                                                       \tag{1}
$$
Here $c,C>0$ depend only on $k,d,C_0$ and may change. The bound holds simultaneously for all $f$. In particular for fixed allowance and large enough sides one can make the ordinary diagonal cost $O(1/b)$ and the probability of an exceptional site at most $e^{-c\sqrt b}$. An event covering the whole volume is unnecessary.

## 2. A fourth moment and a smaller Lipschitz constant

Partition each side into intervals of lengths in $[L,2L]$, attaching any remainder to the last interval, and keep internal bonds on each product box. Set
$$
   H=\Delta_{R,B}+L^{-2}I,\qquad G=H^{-1},
$$
using the positive free-end Laplacian. Write $G^0$ for the scalar inverse for identity transport. Then
$$
     \|G_{xy}\|\le G^0_{xy},\qquad G^0_{xx}\le C,\qquad
          \sum_y(G^0_{xy})^2\le C L,\qquad
          \operatorname{tr}G^2\le C L^4 .                          \tag{2}
$$
Indeed use the [positive path expansion and product cosines](WILSON_RANDOM_PLANE_FORMS.md#2-local-inverse-and-a-matrix-estimate) in three dimensions. The respective scalar diagonal estimates for powers $m=1,2$ are bounded by
$C L^{2m-3}\sum_{|j|\le 4L}(1+|j|^2)^{-m}$, with $j\in\mathbb Z^3$. For the trace sum the diagonal bound on the square, allowing for the fixed vector dimension.

Write $T(z)=\sum_{x,i} A_{xi}z_{xi}=H^{-1/2}\operatorname{diag}_x(\sum_i M_{xi} z_{xi})H^{-1/2}$. For $g$ standard Gaussian on the coefficient list,
$$
             \mathbb E_g\operatorname{tr}T(g)^4\le C L^4,
          \qquad \|T(z)\|_{\rm op}\le C \sqrt L\,|z| .              \tag{3}
$$
For the fourth moment, the three pairings give at most $3\operatorname{tr}(\sum_{xi} A_{xi}^2)^2$. In the crossing pairing use
$|\operatorname{tr}(ABAB)|\le\|AB\|_{\rm HS}^2=\operatorname{tr}(A^2B^2)$ for symmetric $A,B$. The sum of squares is bounded above in positive order by $C G$, since between the two factors $H^{-1/2}$ it has blocks $\sum_i M_{xi}G_{xx}M_{xi}$. Use eigenvalue monotonicity and (2).

For the Lipschitz estimate take $u=H^{-1/2}v$. The map $v\otimes v\mapsto (|u(x)|^2)_x$ is induced by a linear map $A$ on the Euclidean tensor square, with row $x$ obtained by summing the tensor squares of the rows of $H^{-1/2}$ at $x$. Thus $(AA^t)_{xy}=\|G_{xy}\|_{\rm HS}^2$ has row sums bounded by $C L$. It follows that $\sum_x |u(x)|^4\le C L\|v\|^4$. Apply Cauchy in the quadratic form in $v$ to get (3).

## 3. Transferring the tail

The conditional mean of $F$ is zero, by differentiation at zero, and the projections of $\sqrt{b/C_0}\,F$ onto unit vectors have two-sided tails at most $2 e^{-s^2/2}$ by Chernoff. Use [van Handel, *On the subgaussian comparison theorem*, Theorem 1.1](https://web.math.princeton.edu/~rvan/subgnote251220.pdf#page=1) for the conditional distribution on a box. This theorem gives convex order up to an absolute factor. In particular for $t\ge0$
$$
   \mathbb E[e^{t\sqrt b\|T(F)\|_{\rm op}}\mid\mathcal Z]
                    \le \mathbb E_g e^{C t\|T(g)\|_{\rm op}}
                    \le \exp(C t L+C t^2 L) .                      \tag{4}
$$
Here the first test function is convex for fixed matrices. For the second inequality the Gaussian mean is at most $C L$ by (3). To check the fluctuation estimate directly for a Lipschitz function $h$, subtract its mean by Jensen using an independent $g'$. Write $h(g)-h(g')$ as the integral of the derivative along $g'\cos s+g\sin s$ for $0\le s\le\pi/2$. Jensen with the normalized interval and independence of the position and velocity at each $s$ bound the centered exponential moment by $\exp(\pi^2 t^2\operatorname{Lip}(h)^2/8)$. Smooth approximation with the same Lipschitz constant justifies the integral for the matrix norm. Apply (3). The comparisons are pointwise for almost every conditional law using the countable dense set of coefficient tests first.

Take $c$ in the allowed length small enough that $C L\le \epsilon\sqrt b/2$ in (4). Chernoff gives $\Pr(\|T(F)\|_{\rm op}>\epsilon\mid\mathcal Z)\le e^{-c\epsilon^2 b/L}$. Mark every site of a box with that failure. On a successful box use the matrix bound against $H^{1/2} f$, on a failed one the elementary bound $\|V_x\|\le k$. Sum over boxes and restore omitted nonnegative bonds. This proves (1).

## 4. Nonnegative costs on the same scale

Here is a second estimate used to replace connections and discard quadratic remainders. For any fixed dimension $n=3$ or $4$, suppose $0\le Q_x\le K$ and
$$
       \mathbb E\exp\left(\sum_x \theta_x b Q_x/K\right)
                         \le e^{\sum_x\theta_x},\qquad 0\le\theta_x\le1 .
                                                                         \tag{5}
$$
Assume $K\ge1$. On a periodic rectangle with sides at least $L$ and **any** orthogonal connection $U$, even one depending on $Q$, there are indicators $J'_x$ such that simultaneously for all $f$
$$
 \begin{aligned}
   \sum_x Q_x |f(x)|^2
      &\le\epsilon(\mathcal D_U(f)+L^{-2}\|f\|^2)+K\sum_x J'_x |f(x)|^2,\\
     \Pr(J'_x=1)&\le e^{-c\epsilon b/K},
                \qquad 1\le L\le c\sqrt{\epsilon b/K}.
 \end{aligned}                                                         \tag{6}
$$
Use scalar $H^0$ on each box as above and its nonnegative inverse $G^0$. Its maximum entry is bounded by an absolute constant $C_1$ from the diagonal bound and positivity. The four-dimensional cosine sum for the diagonal is bounded by $C L^{-2}\sum_{|j|\le 5L}(1+|j|^2)^{-1}\le C$ in dimension four. Its row sum is $L^2$. Mark the box if any row of $G^0\operatorname{diag}(Q)$ has sum exceeding $\epsilon$. Use (5) with $\theta_y=G^0_{xy}/C_1$ supported on the box. The probability is at most
$$
                (2L)^n\exp\big((L^2-\epsilon b/K)/C_1\big)
                        \le e^{-c\epsilon b/K}
$$
for sufficiently small length constant. On other boxes, the spectral radius is bounded by the maximum row sum. By similarity the symmetric matrix $(H^0)^{-1/2}\operatorname{diag}(Q)(H^0)^{-1/2}$ has norm at most $\epsilon$. Use the scalar test $|f|$ and the inequality $\big||f(x)|-|f(y)|\big|\le|f(x)-U_{xy} f(y)|$. This proves (6). No independence or assumption on the distribution of the connection was used.

Condition (5) is preserved with larger $K$ by a deterministic nonnegative matrix of bounded row and column sums applied to the list of $Q$. For common bound $A\ge1$ on both sums take $K'=AK$. The transposed coefficients divided by $A$ belong to $[0,1]$ and have sum at most the original sum. Finite sums of possibly dependent lists may be handled by Hölder with a corresponding sum of constants. Conditional expectation of the entire list preserves (5) by Jensen.

