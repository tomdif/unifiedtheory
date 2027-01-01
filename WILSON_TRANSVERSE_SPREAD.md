# How much transverse spread an odd convolution needs

28 December 2026 · Proof for review · [Odd Wilson folds](WILSON_ODD_FOLD_TUBES.md) · [Midpoint recovery](WILSON_FOLDED_CONVOLUTION.md)

## 1. A test on just a set of translations

Use the limiting probability density $f$ from [the odd fold criterion](WILSON_ODD_FOLD_TUBES.md#1-one-translation-distribution-and-zero-momentum-gaps) on the connected torus $\mathbb T^2$. Let $0<d\le1/2$ and suppose
$$
     |\{\alpha:f(\alpha)\ge \eta\}|\ge d,\qquad 0<\eta\le1,\qquad
     k=1+\lceil 2/d\rceil .
$$
Then
$$
               \inf f^{*k}\ \ge\ \eta^k(d^2/16)^{k-1}.             \tag{1}
$$
For $d\ge c_0 Q^{-m}$ with fixed $c_0>0,m\ge0$, take $C$ in that criterion large enough. At the specified $B$ and with the gap test at $2(2k+1)B$, it suffices that
$$
                      -\log\eta\le QB/(10^6 k).
$$
Indeed $(k-1)\log(16/d^2)=o(QB)$. Thus the test tolerates a very small density on the chosen set and no lower bound elsewhere. The size and threshold must be prescribed consistently with the tested length.

For the proof let $A$ be a measurable subset of the indicated set of measure $d$. Write $r=d^2/16$ and $E_j=\{1_A^{*j}\ge r^{j-1}\}$ of measure $e_j$. Initially $e_1=d$. Apply [Tao's integrated convolution inequality, in Christ and Iliopoulou, §2, (2.1)](https://arxiv.org/pdf/1808.08368#page=8) to $E_j,A$ with $\tau=d/4$. For $u=1_{E_j}*1_A$ this gives
$$
  \tau\min(e_j+3d/4,1)\le\int\min(u,\tau)
                      \le r+\tau|\{u\ge r\}|.
$$
Since $\{u\ge r\}\subset E_{j+1}$ up to null sets,
$$
                    e_{j+1}\ge\min(e_j+d/2,1-d/4).
$$
In particular $e_{k-1}\ge1-d/4$. At every point, $1_{E_{k-1}}*1_A\ge e_{k-1}+d-1\ge3d/4\ge r$. This proves (1) by the last convolution. The connected group inequality is used **after** mesh refinement. On a fixed even grid the indicator of a proper subgroup can fail (1) at every convolution power.

## 2. Two ways to certify the set size

The following are sufficient, with no assumed signs on the Fourier coefficients of $f$.

1. If $\int f^2\le M$, then $|\{f\ge1/2\}|\ge1/(4M)$ by Cauchy–Schwarz and $\int f=1$. Thus a bound by $C_0 Q^m$ on that single second moment works with $d=(4C_0 Q^m)^{-1}$ for $C_0 Q^m\ge1$. For the Wilson trace this integral, up to an absolute exponentially small error, is the neutral ordinary thermal sum at time $2B$ over states with $p_y=0$, in Perron units. Indeed the sum of squares of the Fourier coefficients uses a single low term with sign squared one at each label by [the odd fold calculation](WILSON_ODD_FOLD_TUBES.md#2-what-the-odd-power-preserves). The high terms at the two clocks are bounded in absolute sum by $e^{-QB/130}$, the rescaled vacuum coefficient differs from one by at most that amount, and the unrestricted sum is bounded by $e^{o(QB)}$.
2. Suppose the relative entropy $D_f=\int f\log f$ is at most $M$ with $M\ge0$. If $A=\{f\ge1/2\}$ has mass $p=\int_A f\ge1/2$, Jensen on the two sets gives
$$
               D_f\ge p\log(1/|A|)-\log 2.
$$
Thus $|A|\ge e^{-2M}/4$. An entropy bound $M\le(m/2)\log Q+C_0$ suffices, using $d=e^{-2C_0}Q^{-m}/4$ for $C_0\ge0$. One can also use $A=\{f\ge\eta\}$ with $p\ge1-\eta$ for a smaller threshold and improve the coefficient to $1/(1-\eta)$ in the exponent for $d$.

Neither estimate is obtained from the ordinary thermal bound alone. That bound allows log multiplicities of order $P(1+\log B)$, whereas at the largest permitted $P$ a fixed power of $Q$ only has logarithm $O(\log Q)$. The convolution test itself permits sharper concentration than either sufficient condition, for example if a tiny component is spread over all shifts.

