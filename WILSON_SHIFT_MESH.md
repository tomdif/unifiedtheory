# A spatial shift close to half a period on arbitrary refining meshes

31 December 2026 · Proof for review · [Fixed-distance estimate](WILSON_SHIFT_DISTANCE.md) · [One-shift passage](WILSON_ONE_SHIFT.md) · [Checks](scripts/check_wilson_shift_mesh.py) · [Record](data/wilson_shift_mesh.json)

## 1. Why the shift matters

The [fixed-distance argument](WILSON_SHIFT_DISTANCE.md#1-bounds-on-the-actual-periodic-wilson-transfer) uses increasing powers of two dividing the spatial side to create many distinct multiples of each odd momentum. In the [mesh convention of the proposed construction](WILSON_CONTINUUM_BRIDGE.md#2-what-the-local-source-supplies), $L=PD$ with $D$ a product of odd blocks. Increasing $D$ alone adds no factors of two. The following bound avoids any such requirement. It changes the translation by a bounded number of ticks at fixed physical size when the earlier thermal trace is bounded. The [one-shift theorem](WILSON_ONE_SHIFT.md#1-result-and-quantifiers) explicitly allows this.

Take the positive all-sector Wilson transfer $Q$ on the spatial cube of side $L$ ticks divided by its Perron eigenvalue. Use the same coefficient and side at all clocks. For a translation by $h$ ticks along one axis write $V_h$ for the spatial unitary and
$$
 Z_t=\operatorname{Tr}Q^t,\quad F_t(h)=\operatorname{Tr}(V_h Q^t),
                \qquad \chi_t(h)=F_t(h)/Z_t .
$$
Let the positive time $t$ be divisible by four. Suppose $Z_{t/2}\le K$ with $K\ge1$. Set
$$
    R=\lceil 2K\rceil,\qquad
    B=\operatorname{lcm}(1,\ldots,R),\qquad
    m=\lceil128R^2\sqrt K\rceil,\qquad
    h=B\left\lfloor L/(2B)\right\rfloor .
$$
Assume $L\ge4B$ and $t\ge16m$. Then $L/4\le h\le L/2$ and $|h-L/2|<B$. The following finite bounds hold,
$$
 \boxed{\displaystyle
       \chi_t(h)\ge\frac{1}{4K^2\,7^{4m}},\qquad
       1-\chi_v(h)\le 2K\exp\left(-\frac{2v/t-1}{2R^2}\right)
                         \quad(v\ge t/2).}                          \tag{1}
$$
Use integral clocks for all partition functions. These are two different regimes. The first guarantees a strictly positive overlap at the target time. The second gives an exponential decay estimate **on the same spatial box** with a rate and prefactor depending on $K$.

For a fixed physical period $P$, take $4\mid\ell$, $\ell/D\to a>0$, $\ell\le L/2$. Suppose that on the meshes under consideration
$$
                               Z_{\ell/2}\le K_P<\infty .            \tag{2}
$$
Use $t=2\ell$ and $K=K_P$. On all sufficiently fine such meshes the loss in distinguishing the anchor and its translate at time $\ell$ on the original ring is bounded below by a positive number depending only on $P,a,K_P$. This statement needs **no momentum tightness or divisibility growth**. Section 3 makes the loss explicit for both the positive-part score and the mixed signed score. The earlier trace premise and uniformity as $P$ grows are separate issues. In particular it is not legitimate to hold $K_P$ constant across volumes without proof.

## 2. Excluding the low-order phases and filtering in time

In a simultaneous eigenbasis of $Q$ and the unit spatial translation, write $\lambda_j$ for a positive eigenvalue and $u_j$ for its unit complex phase. Call an entry active if $u_j^h\ne1$. For $r=t/2$,
$$
         u_j^h\ne1\quad\Longrightarrow\quad
                     1-\lambda_j^r\ge\frac{1}{2R^2}.                \tag{3}
$$
In fact the order of $u_j$ is greater than $R$ by the choice of $h$. For a normalized eigenfunction $f$, take $f_k=|f|(f/|f|)^k$ with value zero where $f=0$. Then $\|f_k\|=1$ and its phase is $u_j^k$. The elementary circle estimate $|z^k-w^k|\le k|z-w|$ for unit phases and the nonnegative kernel of $Q^r$ give
$$
 \langle f_k,Q^r f_k\rangle
   \ge k^2\lambda_j^r-(k^2-1)\langle |f|,Q^r|f|\rangle
   \ge 1-k^2(1-\lambda_j^r).
$$
This follows by integrating half the squared phase difference times $|f(x)f(y)|Q^r(x,y)$. If (3) failed, $f_1,\ldots,f_R$ would be orthonormal by their different phases, each with quadratic form greater than $1/2$. Their sum would contradict $Z_r\le K$. This proves (3). Taking the real part in $Z_v-F_v(h)$, using $Z_v\ge1$ and summing the active terms with weights $\lambda_j^r$ proves the second part of (1).

To get a **lower** bound on $F_t(h)$ take
$$
     b=2\left\lfloor\frac{t}{16m}\right\rfloor,\qquad
     t_0=t-2(m-1)b,\qquad
     p_m(x)=\left(\frac{1-T_m(2x-1)}{2m^2(1-x)}\right)^2
                      =\sum_{j=0}^{2m-2}c_j x^j .
$$
Use the limiting value at one. Here $T_m$ is the Chebyshev polynomial of the first kind. The [elementary Fejér estimates](WILSON_SHIFT_DISTANCE.md#4-a-polynomial-supported-on-clocks-close-to-the-target) give $0\le p_m\le1$, $p_m(1)=1$, $p_m(x)\le[m^2(1-x)]^{-2}$ on $[0,1)$ and $\sum|c_j|\le7^{2m-2}$. Since $t/(16m)\le b\le t/(8m)$ and $t_0\ge3t/4$,
$$
     1-\lambda_j^b\ge(b/r)(1-\lambda_j^r)\ge1/(16mR^2)
$$
on all active entries. The total absolute active contribution to $\sum_j c_j F_{t_0+jb}(h)$ is at most $K(16R^2/m)^2\le1/64$. All other entries have phase one and nonnegative weight. They include the Perron contribution one. In particular this filtered trace is at least $1/2$.

For every $u=t_0+jb$ in the sum we have
$$
            F_u(h)\le F_t(h)^{(u-r)/(t-r)}
                         Z_r^{(t-u)/(t-r)}
                     \le\sqrt{K F_t(h)} .
$$
Indeed apply the [positive path interpolation inequality (9)](WILSON_SHIFT_DISTANCE.md#5-interpolation-and-the-shifted-partition-function) to each column of $Q^{r/2}$ and its translate at the even intervening lengths $u-r,t-r$. Integrate using Hölder. The product of the column norms integrates to $Z_r$ by translation invariance. Finally $F_t(h)\le K$ and $(u-r)/(t-r)\ge1/2$. Thus $1/2\le7^{2m-2}\sqrt{KF_t(h)}$. Use $Z_t\le K$ to conclude (1).

## 3. A loss on the original four-cube

For this section take $L=2n$ and $H=V_h$ at the chosen index. For $0<\ell\le L/2$ abbreviate
$$
 A=Q^\ell(Y,x),\quad B'=Q^\ell(HY,x),\quad
 D_0=Q^{L-\ell}(Y,x),\quad D_1=Q^{L-\ell}(HY,x),\quad C=\min(A,B').
$$
The two pairs $(A,B')$ and $(D_0,D_1)$ can be exchanged simultaneously, although $H$ may have order greater than two. Reflect the chosen axis by $J$ and use $(Y,x)\mapsto(JHY,Jx)$, since $HJH=J$ and the Wilson action respects the reflection. In particular $\langle C,A\rangle=\langle C,B'\rangle$ and $\langle C,D_0\rangle=\langle C,D_1\rangle$, where brackets mean integration of the product over the two endpoint variables.

Use $U_\ell=(1-B'/A)_+$ in the ordinary law and $W_\ell=(A-B')/(A+B')$ in the two-sign [mixed law](WILSON_SHIFT_SWEEPS.md#1-a-necessary-stability-property-for-a-gapless-limit) using $Y,HY$ as the two choices at each end. Put $m_\ell=\mathbb E_0 U_\ell^2$ and $\xi_\ell=\mathbb E W_\ell^2$. We have
$$
 \begin{aligned}
       1-m_\ell&\ge\langle C,D_0\rangle/Z_L,\\
       1-\xi_\ell&=\frac{2}{Z_L+F_L(h)}
              \int\frac{AB'}{A+B'}(D_0+D_1)
         \ \ge\ \langle C,D_0\rangle/Z_L .
 \end{aligned}
$$
The first uses $1-U_\ell^2\ge1-U_\ell=C/A$. The second uses the mixed density $(A+B')(D_0+D_1)/[2(Z_L+F_L(h))]$ and $2AB'/(A+B')\ge C$. At the midpoint $m_n=1-\chi_L(h)$ by exchange and $\xi_n=(1-\chi_L(h))/(1+\chi_L(h))$ by squaring.

Let $q=\ell/2$ and $\vartheta=(\ell-q)/(L-\ell-q)$, with $\ell$ divisible by four. Interpolating the columns of $Q^{q/2}$ between the even lengths $\ell-q$ and $L-\ell-q$ gives
$$
     A\le D_0^\vartheta
                [Q^q(Y,Y)Q^q(x,x)]^{(1-\vartheta)/2}.
$$
By exchange and Hölder,
$$
 F_{2\ell}(h)=\int AB'\le2\langle C,A\rangle
         \le2\langle C,D_0\rangle^\vartheta Z_q^{1-\vartheta}.
$$
Here use $C\le A$ for the factor involving the diagonal kernel and apply $\|Q^\ell\|\le1$ to the vector $\sqrt{Q^q(x,x)}$. As $Z_{2\ell}\ge Z_L\ge1$, (1) and (2) give
$$
 \boxed{\displaystyle
       \min(1-m_\ell,1-\xi_\ell)\ \ge\
         \left(\frac1{8K_P^2\,7^{4m}}\right)^{1/\vartheta}
                    K_P^{-(1-\vartheta)/\vartheta}.}               \tag{4}
$$
The power $1/\vartheta=2L/\ell-3$ stays bounded at a fixed physical lag on a fixed physical box. No conclusion about its behavior at fixed lag as $P\to\infty$ is implicit here.

### The loss occurs after the first tick

For any two distinct candidate placements the [adjacent-slice alignment estimate](WILSON_SHIFT_ALIGNMENT.md#1-an-obstruction-for-the-physical-strip) gives an error at most $\epsilon=C_0 e^{-c_0 L^3}$ on an ordinary adjacent pair when $\beta,L$ are sufficiently large. To transfer this to the mixed law consider **any** error event on the first adjacent pair and write $T$ for the kernel $Q$ times its indicator. Its ordinary probability is $\epsilon_T=\operatorname{Tr}(TQ^{L-1})/Z_L$. For a translated closing, even with the opposite displacement,
$$
 \begin{aligned}
 |\operatorname{Tr}(T Q^{L-1}V_h)|
       &\le \|TQ^{n-1}\|_{\rm HS}\|Q^n V_h\|_{\rm HS}
        \le Z_L\sqrt{\epsilon_T}.
 \end{aligned}
$$
Indeed the first squared norm is $\operatorname{Tr}(T^*T Q^{L-2})$, at most $\operatorname{Tr}(Q T Q^{L-2})$ by **pointwise** domination $T^*\le Q$ and nonnegative kernels. The second squared norm is $Z_L$. With negative initial sign, first change the integration variable to the actual starting anchor. The event of misidentifying which placement was used is contained in the alignment error on this actual pair. Normalize by the mixed partition $(Z_L+F_L(h))/2\ge Z_L/2$. The error in guessing $\sigma$ from the two adjacent slices is at most $2\sqrt\epsilon$. The conditional mean minimizes squared error, so
$$
                       1-\xi_1\le8\sqrt\epsilon .                  \tag{5}
$$
Consequently (4) at $\ell$ gives a positive mesh-uniform lower bound on $\log(\xi_1/\xi_\ell)$ at the specified fixed period and lag under (2). This concerns a genuine loss after the first tick. The comparison in (5) itself uses no earlier trace bound.

The signed heat identity and the update bounds [in the sweeps note](WILSON_SHIFT_SWEEPS.md) work for this choice of $h$. They only use the two choices at the anchor and the positive crossing factors. At a general shift the simple half-turn antisymmetry in $Z$ need no longer hold. The conditional mean of $W$ given $Y$ is still zero, since both diagonal kernels at the two anchors agree by translation invariance and the two cross kernels agree by symmetry.

## 4. Where fixed-volume positivity stops

There is an elementary obstruction to extending (2) and positivity alone to a volume-uniform rate. Consider a transfer on the circle of $L$ sites with unit shift $S$,
$$
       Q=\exp\left(\frac{L}{4\pi^2}(S+S^{-1}-2I)\right).
$$
It is a symmetric strictly positive Markov kernel with nonnegative spectrum, invariant under translations and reflection. This auxiliary example has no Wilson spatial plaquettes or reconstructed field. In the centered frequency labels its eigenvalues satisfy
$$
       \lambda_k^L=\exp[-L^2\sin^2(\pi k/L)/\pi^2]
                \le e^{-4 k^2/\pi^2}.
$$
At each fixed physical period and positive physical lag the earlier trace is bounded in refinement by a convergent Gaussian series. Even $Z_{L/2}$ is bounded independently of both cutoffs. For every $h/L\to1/2$, dominated convergence gives
$$
       1-\chi_L(h)\ \longrightarrow\
      \frac{2\sum_{k\in\mathbb Z,\ k\ {\rm odd}} e^{-k^2}}
           {\sum_{k\in\mathbb Z} e^{-k^2}}\ \in(0,1) .
$$
The strict upper bound follows by pairing the alternating series, since $1-2/e>0$. Thus the rate per period tends to zero, consistent with $-D\log\lambda_1\sim1/P$. The one-tick displacement, in contrast, is concentrated within a vanishing fraction of the circumference by the second moment of the walk. The distinction between the early and physical scales does not by itself force the required rate.

For the actual field the missing estimate concerns **accumulation** of losses in a growing volume. Taking a fixed physical lag above leaves a prefactor depending on $K_P$, and even a single constant lower bound on lost fraction would be insufficient if it could be used only once. The local update comparison [equation (9)](WILSON_SHIFT_SWEEPS.md#5-updating-every-raw-pair-without-using-the-rest-of-the-ring) and the [count of invariant states at a logarithmic clock](WILSON_SHIFT_INFRARED.md#1-what-follows-on-the-accepted-hierarchy) give other ways of formulating the missing uniform input.

## 5. Checks

~~~sh
python3 -B -W error scripts/check_wilson_shift_mesh.py | diff -u data/wilson_shift_mesh.json -
~~~

The replay checks the order argument for several highly composite and odd sides, the filter estimates, path interpolation and the two sign comparisons with noninvolutive translations, and the auxiliary circle limit. The analytic statements above are proofs for review.
