# What a distant Wilson wall can change in the covariance

31 December 2026 (New York) · Conditional proof for review · [Midpoint trace](WILSON_MIDPOINT_TRACE.md) · [Windows](WILSON_MIDPOINT_WINDOWS.md) · [Checks](scripts/check_wilson_midpoint_covariance.py) · [Record](data/wilson_midpoint_covariance.json)

## 1. A source for the overlap

Use the [strip law](WILSON_MIDPOINT_TRACE.md#1-statement) with $8\mid N$, $N\ge16$, $k=N/4-1=2l+1$, $T=N-k$, $m=N/8$. The spatial periods are $2N$, $S=(2N)^3$. We use all sectors and work at the unchanged coefficient $b$. With $A$ the left end, $Z=X+Y$ in the common frame and $O_s=\sqrt{s}\,Z+G$, write
$$
 C_A=\operatorname{Cov}(Z\mid A,O_s),\quad
 \overline C=\mathbb E[C_A\mid O_s],\quad
 K=K_s(O_s)=\operatorname{Cov}(\mathbb E[Z\mid A,O_s]\mid O_s).
$$
Put $f(s)=\mathbb E\mathrm{Tr}\,K$ and $v_2(s)=\mathbb E\|C_A-\overline C\|_{\rm HS}^2$. All these symbols concern the same strength. The exact finite identity is
$$
 \boxed{\displaystyle
 f(0)=0,\qquad
 f'(s)+\mathbb E\mathrm{Tr}\,K^2+
       2\mathbb E\mathrm{Tr}(K\overline C)=v_2(s).}                 \tag{1}
$$
Thus the two-prediction overlap is controlled by how the conditional covariance changes with the end. To prove (1), total covariance gives $C=\operatorname{Cov}(Z\mid O_s)=K+\overline C$. Write $f$ as the difference of the two mean conditional variances of $Z$. By the [Gaussian derivative identity](WILSON_POSTERIOR_RESPONSE.md#2-a-fixed-prior-identity) with feature $Z$ under the original and the end-conditioned law, $f'=\mathbb E\mathrm{Tr}(C_A^2-C^2)$. Expand both squares. At zero, simultaneous vertex gauge rotations of the central cuts leave $A$ fixed, so $\mathbb E[Z\mid A]=0$. The same bounded-field argument justifies the right derivative at zero.

Both loss terms on the left are nonnegative since $K,\overline C$ are positive semidefinite. In particular
$$
 \mathcal A^2\le b\int_0^b\mathbb E\mathrm{Tr}\,K^2 ds
    \le b\left[\int_0^b v_2(s)ds - f(b)\right].                    \tag{2}
$$
Under $U_{N/2}\le1$, a bound of $.0553613841$ on the final expression would suffice for the [stronger overlap test](WILSON_MIDPOINT_TRACE.md#6-a-test-from-two-independent-predictions). For intervals $[a,d]\subset[0,b]$ use $(d-a)[\int_a^d v_2(s)ds+f(a)-f(d)]$. Controlling the integrated cost on $[0,a]$ alone does not bound $f(a)$. A bound at the single point $s=0$ also leaves the integrated estimate open.

## 2. Initial covariance change for the entire left end

Let $W_e=X_e\cdot Y_e$ for the temporal plaquette through spatial edge $e$. Assume $z(m)=O(1)$ and the following susceptibility on the ordinary ring of time **$m$** with the same spatial sides. For all real $d$ with $\|d\|_2=1$ and some $0\le\gamma\le2$ assume
$$
 \operatorname{Var}_{m}\left(\frac1{\sqrt m}\sum_{t=0}^{m-1}
                      \sum_e d_e W_{t,e}\right)\le C b^{-\gamma}. \tag{3}
$$
Then
$$
 \boxed{\displaystyle
 f'(0+)=v_2(0)=\sum_e\operatorname{Var}
        \big(\mathbb E[W_e\mid A]\big)
        \le C' N^{-1/9}b^{-7\gamma/9}.}                            \tag{4}
$$
This concerns the full left-end sigma algebra. The earlier [bounded-feature derivative](WILSON_POSTERIOR_RESPONSE.md#5-the-initial-response-and-temporal-susceptibility) concerns one specified unit feature of a periodic cut. The variance on the left of (4) uses the actual strip distribution of $A$.

For the equality use the independent common vertex gauges of the two middle cuts, still available when $A$ is fixed since $l\ge1$. Distinct spatial edges have an unpaired vertex sign, so their cross second moments vanish. On one edge, the independent left and right quaternion rotations make the block scalar with diagonal $(1+\mathbb E[W_e\mid A])/2$. Subtracting the arithmetic mean block and summing the squares of its four diagonal entries gives precisely (4).

For the bound use Perron-normalized $Q$. Let $M_e$ be one ordinary gauge-projected step marked by $W_e-\mathbb E_m W_e$. Write $M_d=\sum d_e M_e$. By [the positive time sum](WILSON_POSTERIOR_RESPONSE.md#using-positivity-to-retain-the-full-factor-of-time) at period $m$, including the subtracted centering of that ring,
$$
 \sum_{i,j}\left(\sum_{t=0}^{m-2}q_i^t q_j^{m-2-t}\right)
               |(M_d)_{ij}|^2\le C z(m)b^{-\gamma}.
$$
Indeed the equal-time variance in (3) is nonnegative and each remaining lag contributes the trace of the product of two marked operators separated by the indicated transfer powers. The marked transfer is real symmetric by reflection. By the arithmetic-geometric mean bound the parenthesis is at least $(m-1)(q_iq_j)^{(m-2)/2}$. Thus
$$
           \|Q^{(m-2)/4} M_d Q^{(m-2)/4}\|_{\rm HS}^2
                           \le C b^{-\gamma}/N .                    \tag{5}
$$
Fractional powers here are spectral powers.

Write $D_t(a)=Q^t(a,a)$ by spectral sum and $w=Q^k v$, where $v=\sqrt{D_T/z(T)}$. The conditional mean of the marked plaquette at given $A=a$ in the strip is $B_e(a)/w(a)$ for $B_e=Q^l M_e Q^l v$. Insert (5) between the two residual powers $Q^{l-(m-2)/4}$ and take the supremum over unit $d$. The squared row norm on the left is $D_{k-m/2}(a)$ and the right vector has norm at most one. Therefore
$$
 \sum_e B_e(a)^2 \le C b^{-\gamma}D_{k-m/2}(a)/N .
$$
This is where the sum over every spatial edge avoids a direct factor of $S$. Also $|B_e(a)|\le 2w(a)$ pointwise. Since $A$ has density $v w/M$ and an arbitrary center bounds the variance from above, the sum in (4) is at most
$$
 \frac1M\int v(a)w(a)\min\left\{12S,\
      \frac{C b^{-\gamma}D_{k-m/2}(a)}{N w(a)^2}\right\}da .          \tag{6}
$$

## 3. Integrating the small denominators

Positivity of the kernel of $Q^k$ and the triangle inequality on the vector with coordinates $q_i^{T/2} h_i(a)$ imply
$$
             w(a)\ge\sqrt{D_{T+2k}(a)/z(T)}.
$$
In (6) use $\min(u,h)\le u^{1-\theta}h^\theta$ at $\theta=7/9$. The remaining integral apart from the prefactors is bounded by
$$
 \int v w^{1-2\theta} D_{k-m/2}^{\theta}
 \le z(T)^{\theta-1}\int
       \frac{D_T^{1/2}}{D_{T+2k}^{\theta-1/2}}
                D_{k-m/2}^{\theta} .
$$
Put $p=T-(2\theta-1)k/(1-\theta)=N-7k/2\ge m$. The weighted identity $T=2(1-\theta)p+(2\theta-1)(T+2k)$ and pointwise log convexity in the spectral time give
$$
             D_T^{1/2}\le D_p^{1-\theta}D_{T+2k}^{\theta-1/2}.
$$
By Hölder the last integral is at most $z(p)^{1-\theta}z(k-m/2)^\theta=O(1)$ since $k-m/2\ge m$ for large $N$. Also $1/M\le z(T)/z(N)$. The remaining prefactor is $O(S^{2/9}(b^{-\gamma}/N)^{7/9})$, proving (4).

For other odd $k$ proportional to $N$ and an earlier period $m$ proportional to $N$ with (3) and $z(m)=O(1)$, the same argument gives $O(N^{3-4\theta}b^{-\theta\gamma})$ when $1/2<\theta<1$, $k\ge3m/2$ and $N-\theta k/(1-\theta)\ge m$. For example if $m=N/8$ and $k$ is the smallest odd integer at least $3N/16$, take $\theta_N=(N-m)/(N-m+k)=14/17+O(1/N)$ so that $p=m$ exactly. For $b\asymp\log N$ this gives $O(N^{-5/17}b^{-14\gamma/17})$ because $N^{O(1/N)}$ and $b^{O(1/N)}$ are bounded. This changes the observation experiment. It still has $k\le N/4$ for the finite trace implications. No uniform remainder in observation strength is claimed.

## 4. Verification

~~~sh
python3 -B -W error scripts/check_wilson_midpoint_covariance.py | diff -u data/wilson_midpoint_covariance.json -
~~~

The [checks](scripts/check_wilson_midpoint_covariance.py) include 1,922 exact choices of the time and interpolation parameters, 192 positive transfers with bounded symmetric insertions, and 16 scalar Gaussian models for the integrated identity (1). The latter two are numerical diagnostics. This argument is separate from the Lean count for the midpoint and window calculations. Neither (3) on the required sequence nor the positive-strength bound in (2) is established here.
