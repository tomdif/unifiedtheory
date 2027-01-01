# A growing range of exponential moments for two opposite Wilson steps

31 December 2026 (New York) · Conditional proof for review · [Trace bound](WILSON_SEAM_CONTRAST.md) · [Separation](WILSON_SEPARATED_INSERTIONS.md) · [Layer averages](WILSON_LAYER_CONCENTRATION.md) · [Both endpoints](WILSON_SEAM_ENDPOINTS.md) · [Checks](scripts/check_wilson_seam_fluctuations.py) · [Record](data/wilson_seam_fluctuations.json) · [Lean](UnifiedTheory/Audit/WilsonSeamFluctuations.lean)

## 1. Part of the signed integral can be evaluated

Use the [two opposite steps](WILSON_SEAM_CONTRAST.md#1-two-measurements-on-a-single-box) of the ordinary four-dimensional $SU(2)$ Wilson box, time $N$, spatial sides $2N$, $S=(2N)^3$, $m=N/2$, $128\mid N$. Let $b\asymp\log N$ be the same bare coefficient as on the actual reference cube, keeping every electric sector. For $\mu_N(g,h)$ leave the first direction at $b$, use $g,h$ on the temporal plaquettes in directions two and three on steps $0,m$ respectively, and take the expected half-trace of one such plaquette on step zero. The estimates below on ordinary probabilities use the **unmodified** action at $b$ throughout.

Keep the following hypotheses at each fixed reference index.

* Assume the ordinary and diagonal transfer identities, the short central pressure bound, and the quantitative [opposite-slab input (1)](WILSON_LAYER_CONCENTRATION.md#1-the-estimate-and-the-extra-input) on the actual even reference cube of side $N\le n_0\le C_{\rm ref}N$. In particular this uses S1, beyond qualitative non-splitting.
* For a deterministic reference center $w$ put $X_f=b^{\gamma/2}(w-W_f)$ with $W_f$ a plaquette half-trace and $0\le\gamma\le2$. Use
$$
       \log\mathbb E e^{\sum_f c_f X_f}
                 \le C+C\sum_f c_f^2,\qquad
                          b^{\gamma/2}\|c\|_\infty\le c_0 .         \tag{1}
$$
We use this on the ordinary test box and on small boxes of side $o(N)$ on the reference. It suffices to use $\gamma=0$ with the [bounded curvature and strip comparison](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size). The [sharper susceptibility hypothesis](WILSON_SMALL_PLAQUETTE_SOURCES.md#3-arbitrary-weak-sources-on-the-two-rectangles) allows $\gamma=2$. For the full test box, partition any support into a bounded number of boxes of widths at most $N/4$ in all axes and use Hölder, exactly as for the two slabs. The same argument uses the enlarged reference cube when the reference has no extra divisibility. The additive constant in (1) is allowed. The proof does not infer any of these hypotheses from the desired mass gap.

Put
$$
        T=N^{1/80},\qquad w_N=\frac{b^{\gamma/2}}{\sqrt S}\,T.
$$
Under these conditions,
$$
 \boxed{\displaystyle
   0\le32N^3\int_{b-y}^{b}
          [\mu_N(g,b)-\mu_N(g,g)]\,dg
                \le N^{-.001+o(1)}\quad (0\le y\le w_N).}           \tag{2}
$$
In particular the last interval can be removed even with $N^{1/80}$ multiplying the natural standard-deviation scale of the coefficient. Equation (11) of the [one-box calculation](WILSON_SEAM_CONTRAST.md#removing-a-short-final-interval-under-the-source-assumption) allowed a factor tending to zero under the source hypothesis alone.

For clarity, write
$$
   X_{j,x}=\sum_{i=2,3} X_{(j,x),ti},\qquad
   Z_j=S^{-1/2}\sum_x X_{j,x},\qquad
   \sigma_N^2=\operatorname{Var} Z_0 ,
$$
where $ti$ denotes the time-space plaquette of direction $i$. We prove the uniform real estimate
$$
 \boxed{\displaystyle
    \log\mathbb E\exp(t_0 Z_0+t_m Z_m)
       =\tfrac12(t_0^2+t_m^2)\sigma_N^2+O(N^{-.001+o(1)})
                \qquad (|t_0|,|t_m|\le T).}                       \tag{3}
$$
The center $w$ is allowed to differ from the actual plaquette mean on this rectangle. For the ratio yielding (2), any common linear term would cancel anyway. We establish (3) without assuming a limiting variance. Three issues are important. High temporal differences preserve a large part of the layer sum. Widely separated insertions of these differences have very small moments. The remaining quadratic coefficient must concentrate with a sufficiently small exceptional probability to use it under an exponential.

## 2. Replacing the layer by a difference in time

Throughout use $p$ the largest even integer at most $N^{.026}$. Let $P=1-A$ be the [polynomial-reproducing filter (7)](WILSON_SEPARATED_INSERTIONS.md#5-a-time-average-that-reproduces-polynomials) with stride one, $D$ the nearest odd integer to $N^{.052}$ and $q=200000p$. Use
$$
        B_{j,x}=P X_{j,x},\qquad
        Y_j=P Z_j,\qquad U_j=A Z_j,\qquad Z_j=Y_j+U_j .
$$
The shifts are $O(N^{.078})$. The filtered readings $B$ have expectation zero, sup norm at most $C b\log N$ and filter coefficient sum in absolute value $O(\log N)$. For two real parameters $s=(s_0,s_m)$ with $\|s\|_\infty\le N^{.10}$ the source estimate gives
$$
     \log\mathbb E e^{s\cdot U}\le C+C |s|^2/D,\qquad
     \log\mathbb E e^{s\cdot Y}\le C+C |s|^2.                      \tag{4}
$$
Indeed different shifts of one layer use different steps, the two groups of shifts are disjoint, and the squared coefficient sum of $A$ is $O(1/D)$. All individual coefficients including the scaling by $b^{\gamma/2}$ tend to zero. In particular $\mathbb E U_j^2=O(1/D)$ by the two signs at $\sqrt D$, and $\mathbb E Y_j^2=O(1)$.

Take a spatial radius $R=\lceil N^{.190}\rceil$. For an ordered tuple of at most $p$ sites on the two steps, count repetitions. Join distinct labels on the same step if their spatial distance is at most $R$. There are no edges between steps. If any label is isolated, the product of the corresponding $B$ readings has expectation of modulus at most $N^{-19p}$ by [the separation proof (3)](WILSON_SEPARATED_INSERTIONS.md#1-what-the-estimate-controls) at
$$
            (a,h,v,u,r)=(.026,.078,.107,.161,.190).
$$
Use (2) there on the isolated label, taking the other filtered marks as whole readings. The spatial separation is measured with the full $2N$ periods. The distinct time levels are already $N/2$ apart.

## 3. Concentrating the coefficient of degree two

For each step define
$$
    B_j^{(2)}
       =S^{-1}\sum_x B_{j,x}\sum_{|y-x|_\infty\le R} B_{j,y},
       \qquad b_N^{(2)}=\mathbb E B_0^{(2)} .
$$
By the isolated-label bound on pairs,
$$
        |b_N^{(2)}-\mathbb E Y_0^2|\le S N^{-19p},\qquad
                b_N^{(2)}=\sigma_N^2+O(D^{-1/2}).                  \tag{5}
$$
The second estimate uses (4) and Cauchy–Schwarz. Time translation gives the same mean at $m$. In particular the deterministic coefficient stays bounded.

We claim
$$
   \Pr\{\max_{j=0,m}|B_j^{(2)}-b_N^{(2)}|>2N^{-.040}\}
                              \le C\exp(-cN^{.027}).              \tag{6}
$$
For this claim we need a small high moment for a **local** reading whose spatial average is $B_j^{(2)}$. Smooth its root by averaging over translations of $I=\{0,\ldots,R-1\}^3$. Namely, use the reading on the reference or test box
$$
      F= R^{-3}\sum_{x\in I} B_{0,x}
                    \sum_{|y-x|_\infty\le R} B_{0,y}.
$$
Its sup norm is $O(R^3 b^2\log^2 N)=o(N^2)$ and the support radius is $O(N^{.190})$. For the high moment put $p_c$ equal to the largest even integer at most $N^{.028}$. We verify $\|F\|_{p_c}\le N^{.028+o(1)}$ on the actual reference.

Embed $I$ and its $R$-neighborhood in a periodic Fourier grid of side $8R$ using the same local offsets, putting the second field to zero outside that neighborhood. There is no wrap error in the comparison to the indicator $K(y-x)=\mathbf 1_{\{|y-x|_\infty\le R\}}$. Write $K(z)=\sum_\xi \widehat K(\xi)e^{2\pi i \xi\cdot z/(8R)}$. The sum of absolute coefficients is at most $C\log^3(2R)$ by factoring the grid into three axes. In one dimension the normalized geometric sum at nonzero $k$ is bounded by $C/\min(k,8R-k)$, and at zero it is at most one.

Each term apart from $\widehat K(\xi)$ is the product of two complex sums of the $B_{0,x}$ with Fourier phases, one on $I$, one on its enlarged box, both divided by $R^{3/2}$. Each real or imaginary part has coefficient norm $O(1)$ on the original $X_f$ since the filter has bounded squared sum and the time shifts are distinct. The largest coefficient is $O(R^{-3/2})$. Thus (1) applies with both signs at $\sqrt{2p_c}$ since $b^{\gamma/2}\sqrt{p_c}/R^{3/2}=o(1)$. For a real sum $V$ this gives $\|V\|_{2p_c}\le C\sqrt{p_c}$ by expanding the hyperbolic cosine and using $(2p_c)!\le(2p_c)^{2p_c}$. Hölder and the Fourier coefficient sum prove the needed bound. Applying [the layer estimate (2)](WILSON_LAYER_CONCENTRATION.md#1-the-estimate-and-the-extra-input) now gives (6). The smoothing is crucial here since the elementary sup bound alone costs a factor $R^3$.

## 4. Summing the configurations with no isolated label

Here is a finite estimate for a graph with $n$ sites and all closed neighborhoods of size at most $d\ge1$. Assign complex numbers $u_i$ to sites, with $u=\max_i|u_i|$. In $\exp(z\sum_i u_i)$ keep just the ordered tuples in which every label has a neighbor at its own site or an adjacent site. The neighbor must be **a different label**. Include the empty tuple. Call this entire function $J(z)$, so that sites may occur with multiplicity.

For small absolute $c>0$ there is a branch of the logarithm zero at zero on $|z|ud\le c$. It satisfies
$$
  \left|\log J(z)-\frac{z^2}2
                          \sum_i\sum_{j\in N[i]}u_i u_j\right|
                \le C n d^2 u^3 |z|^3
                       \qquad (|z|ud\le c/2),                     \tag{7}
$$
where $N[i]$ is the closed neighborhood. If $u=0$ the statement is immediate.

**Proof.** Group by connected components of the occupied sites. Each connected set $A$ with $|A|\ge2$ has weight $\prod_{i\in A}(e^{z u_i}-1)$. For a single occupied site the weight is $e^{z u_i}-1-z u_i$ since it must occur at least twice. Different components cannot meet or be adjacent. These weights include all factorials because the number of interlacings cancels the factorial of the full ordered tuple.

For the induced function $J_\Lambda$ on a subset $\Lambda$ and $i\in\Lambda$, decompose according to the component containing $i$:
$$
      J_\Lambda=J_{\Lambda\setminus\{i\}}
          +\sum_{A\subseteq\Lambda:\ i\in A,\ A\ {\rm connected}}
                    w_A J_{\Lambda\setminus N[A]} .
$$
Here $N[A]$ is the union of the closed neighborhoods. For $|z|ud\le c$ prove inductively that
$$
        \left|J_\Lambda/J_{\Lambda\setminus\{i\}}-1\right|
                                            \le 1/(4d).           \tag{8}
$$
All smaller functions are nonzero by induction and the empty function is one. At size $l$ there are at most $(4d)^{l-1}$ connected sets through $i$. Indeed a rooted ordered spanning tree has shape encoded by the $2(l-1)$ up and down steps in a depth-first traversal, and each edge has at most $d$ choices for a neighbor in a fixed ordering. Use the crude weight bound $(2|z|u)^l$ also for $l=1$. By successive deletion the remaining ratio costs at most $(1-1/(4d))^{-dl}\le 2^l$, using $(1-1/(4d))^d\ge 3/4$. The total in (8) is at most $4|z|u/(1-16d|z|u)$, which suffices for $c=1/64$.

Sum the power-series logarithms of the deletion ratios. Their total modulus is at most $C n/d$ throughout the disk. The linear coefficient vanishes and the quadratic coefficient counts precisely all two-label tuples at equal or adjacent sites, with the factorial two. Cauchy's coefficient bound on this disk and the geometric tail starting at three give (7). No convergence assertion at a fixed nonzero density is used.

## 5. Comparing the exponential moments

Take $|t_0|,|t_m|\le2T$. On the two layers put $u_{j,x}=t_j B_{j,x}/\sqrt S$ and take the site graph of §2. Thus $n=2S$, $d\le C R^3$ and $u\le N^{-1.5+.0125+o(1)}$. In (7), $du=o(1)$ and
$$
       n d^2 u^3\le N^{-1.5+6(.190)+3(.0125)+o(1)}
                       = N^{-.3225+o(1)} .
$$
For $|z|\le2$ the expansion on each field becomes
$$
       \log J(z)=\tfrac12 z^2\sum_{j=0,m} t_j^2 B_j^{(2)}
                                      +O(N^{-.3225+o(1)}).         \tag{9}
$$
The two layers have no edges between them. Nothing in this deterministic calculation assumes independence between the fields at those layers.

We must still justify passing from $J$ to the actual exponential. Let $[\,\cdot\,]_p$ mean sum through degree $p$ in $z$, evaluated at $1$. We have the following three error estimates.

1. **Discarding the ordinary Taylor tail.** For $V=t\cdot Y$ equation (4) bounds $\mathbb E e^{2|V|}$ by $2\exp(C+C|t|^2)$. The absolute Taylor error beyond $p$ in expectation is at most $2^{-p}\mathbb E e^{2|V|}\le e^{-c p}$ since $T^2=N^{.025}=o(p)$.
2. **Omitting tuples with an isolated label.** In degree $k\le p$ there are at most $(2S)^k$ choices of positions. The scalar multiplier per insertion is bounded by $2T/\sqrt S$. After multiplication by $N^{-19p}$ and summing, the error in replacing the expected truncated exponential by $\mathbb E[J]_p$ is at most $N^{-15p}$ for large $N$.
3. **Restoring the series only on the good event.** Let $\mathcal G$ be the event of both deviations being at most $2 N^{-.040}$ in (6). Everywhere $|[J]_p|\le\sum_{k\le p}(nu)^k/k!\le \exp(C p\log N)$. Therefore $\mathbb E\,[|[J]_p|\mathbf1_{\mathcal G^c}]\le e^{-c'N^{.027}}$ by (6), since $.026<.027$. On $\mathcal G$ the coefficients $B_j^{(2)}$ are bounded by (5). By (9), $\max_{|z|=2}|J(z)|\le e^{C(1+T^2)}$ there. Thus on $\mathcal G$ the Taylor tail of $J$ at one is at most $2^{-p}e^{C(1+T^2)}\le e^{-c p}$. We never integrate the untruncated exponential of the random pair coefficient on the bad event.

At $z=1$ on $\mathcal G$, the function $J(1)$ is positive since it is real along the real segment from zero and has no zeros there. Equations (5), (6) and (9) give
$$
  \log J(1)=\tfrac12 |t|^2\sigma_N^2
        +O\!\left(T^2(N^{-.040}+D^{-1/2})+N^{-.3225+o(1)}\right).
$$
The leading exponential is at least one. Consequently the three absolute errors and the omitted probability can also be absorbed in the logarithmic estimate. We obtain
$$
    \log\mathbb E e^{t\cdot Y}
           =\tfrac12 |t|^2\sigma_N^2+O(N^{-.001+o(1)})
                              \quad (\|t\|_\infty\le2T).           \tag{10}
$$

## 6. Restoring the original readings and the physical test

For $\eta=N^{-.026}$ write $L_X(t)=\log\mathbb E e^{t\cdot X}$ for $X=Y,U,Z$. Hölder in both directions gives
$$
 \begin{aligned}
 L_Z(t)&\le (1+\eta)^{-1}L_Y((1+\eta)t)
                  +\frac{\eta}{1+\eta}L_U((1+\eta)t/\eta),\\
 L_Z(t)&\ge (1+\eta)L_Y(t/(1+\eta))-\eta L_U(-t/\eta).
 \end{aligned}                                                      \tag{11}
$$
For $\|t\|_\infty\le T$ the $U$ arguments fit (4), and the total additional error is $O(\eta(1+T^2)+T^2/(D\eta))=O(N^{-.001})$. This proves (3). In particular no small-variance approximation has been exponentiated without tail control.

For $y\in[0,w_N]$ take $t=y\sqrt S/b^{\gamma/2}$. The integral in (2) including its prefactor is exactly
$$
     L_Z(t,t)-L_Z(t,0)-L_Z(0,t) .
$$
This follows by subtracting the log partitions as in [the endpoint identity (11)](WILSON_SEAM_CONTRAST.md#removing-a-short-final-interval-under-the-source-assumption). The reference center cancels. The expression is nonnegative by the same reflected Gram inequality, and all the variance terms in (3) cancel. This proves (2).

**What remains.** Under the above hypotheses it now suffices to establish, at one physical size $N/D_{\rm mesh}\to P_*>0$ on the common coefficients for every sufficiently large fixed reference,
$$
         \limsup_{\rm mesh} N^3 \int_0^{b-w_N}
            [\mu_N(g,b)-\mu_N(g,g)]\,dg\le .002903 .                \tag{12}
$$
The [transfer and reconstruction argument](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test) would give selected mass at least $.02726/P_*$, with $.08376/P_*$ for the smaller allowance $.002898$. The interval proved here grows in normalized fluctuation units but shrinks in the bare coupling. Taking $y=b$ in the filtered argument would violate both $p\gg T^2$ and the small parameter needed in (7). The estimate (12), the referenced history inputs and the continuum construction remain open in this argument.

## 7. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_seam_fluctuations.py | diff -u data/wilson_seam_fluctuations.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_seam_fluctuations.py --lean
~~~

The exact tests compare tuple enumeration with the component recursion on small graphs, check the quadratic coefficient and verify the scale margins. The 64 Fourier comparisons use floating-point arithmetic. The Lean deductions check finite inequalities only. The analytical estimates use the stated transfer and reference inputs.
