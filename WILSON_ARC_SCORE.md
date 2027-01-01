# Changing just one arc of a Wilson ring

27 December 2026 (New York) · Proof for review · [Cut motion](WILSON_CUT_VELOCITY.md) · [Small readings](WILSON_RARE_CUT_VELOCITY.md)

## 1. A length derivative from a motion derivative

Use the ordinary fine Wilson transfer $K$ in Perron units, the positive integer kernels $K_t$, and $z(t)=\operatorname{Tr}K^t$. Time is in ticks in kernel subscripts. Assume the trace and transfer inputs of [the one-cut motion estimate](WILSON_CUT_VELOCITY.md), writing
$$
        s=P D,\qquad B=\lfloor bD\rfloor,\qquad
        b\ge1,\qquad 1+\log z(B)\le M .
$$
We take a fine mesh at fixed $P,b,M$. Assume $t$ and $s-t$ are both at least $80B$. The ring law of the two cuts at distance $t$ has density
$$
            L=K_t K_{s-t}/z(s)
$$
against the product of the two spatial reference measures. **Products of displayed kernels in densities are pointwise.** Change just the first length by $j=1$ or $2$ and put $L_j=K_{t+j}K_{s-t}/z(s+j)$. For any real test $|V|\le1$ of the two cuts,
$$
 \boxed{\displaystyle
    D\left|\int V(L_j-L)\right|
       \le C\left(\frac{\sqrt M}b+\frac M P\right)
                        \left(\int V^2 L\right)^{1/2}+o_D(1) .}      \tag{1}
$$
The constant is numerical and the absolute remainder is uniform in the tested lags and functions at each fixed $P,b,M$. The unchanged kernels along either arc can include other readings if their conditional mean given the two cuts is the **same function** $V$ in both laws.

The main issue is that [the motion estimate](WILSON_CUT_VELOCITY.md#1-small-tests-cost-less) changes the two lengths in opposite directions. The term $M/P$ comes from measuring the part common to the two length derivatives. At $M=O(P^3)$ it can exceed the first term.

## 2. A bounded set of variables before taking the limit

Let $a,c$ denote $K_t,K_{s-t}$ and $\dot a,\dot c$ their separate derivatives in increasing physical length, using the spectral powers at real exponents on the positive spectrum. At this point $a,c$ are unscaled. Use a common positive density $w(x,y)$ on the space of cut pairs to divide all four variables by $\sqrt w$. Choose $w$ so that after division the two kernels and their first two derivatives in the respective lengths are bounded by a constant depending on $M,b$, throughout a physical neighborhood of radius $b/8$. Here we need orders zero, one and two of the kernels. Such a probability density is obtained by normalizing one plus the sum of the squared pointwise suprema of these derivatives. Use probability Haar for both reference measures. The integral before normalization is bounded by the Hilbert–Schmidt estimate of [the conditional root calculation](WILSON_BRIDGE_GRADIENT.md#4-error-from-the-one-step-change-of-a-conditional-mean). The next derivative in physical length is bounded in that norm by the trace at $B$ and the available margins. Apply the fundamental theorem of calculus to representatives, as there. No pointwise bound uniform in $P$ is required.

From now on $a,c,\dot a,\dot c$ denote the **divided** variables at the tested times and integrals of their products use $w$. On any sequence extract a weak limit of the joint law of these variables and $V$, together with convergence of $z(s)$, $D z'(s)$ and $D^2z''(s)$. Primes on $z$ are in ticks. All the variables of the joint law lie in a fixed compact box. Write $z_*,z'_*,z''_*$ for the three scalar limits. We have $z_*\ge1$.

The limit satisfies
$$
          a,c\ge0,\qquad a=0\ \Longrightarrow\ \dot a=0,
              \qquad c=0\ \Longrightarrow\ \dot c=0                 \tag{2}
$$
almost surely. Indeed for fixed small $v>0$ use nonnegative kernels at the two neighboring integer lags displaced by $\pm\lfloor vD\rfloor$. Taylor's bound gives $a\ge v|\dot a|-C_{M,b}v^2$ in the limit, with the same bound on $c$. Use a countable sequence $v\downarrow0$. Signed kernels between integer powers cause no problem. Identity (2) prevents a spurious cross term supported off the limiting probability density.

## 3. The cross term is a trace

On the limiting joint law use probability density $ac/z_*$, writing $\mathbb E_*$ for its expectation. Put $S=\dot a/a$ and $T=\dot c/c$ with default zero at zero denominators. The density integrates to one by the convolution identity. By (2) and differentiation of the same identity at the two separate lengths,
$$
       \mathbb E_* S=\mathbb E_* T=z'_*/z_*,
             \qquad \mathbb E_* ST=z''_*/z_* .                   \tag{3}
$$
The absolute product is integrable since $|\dot a\dot c|$ is bounded. These equalities require no separate control of small denominators.

For every bounded continuous function $G$ of the joint variables the [motion estimate (1)](WILSON_CUT_VELOCITY.md#1-small-tests-cost-less) gives
$$
               |\mathbb E_* G(S-T)|
                     \le C\frac{\sqrt M}{b}\|G\|_{L^2(*)}.
$$
Indeed apply it to the test of the two cuts obtained from $G$ at the original parameters and use that identical test at the lag $t+1$. Choose the fixed first cut at zero and a spare endpoint $40B$ steps beyond the moving cut. Multiply by $D$ and use Taylor expansion of the product after division by $w$. The two norms in the maximum agree in the limit. The constant is independent of the sup norm of $G$ after the mesh limit. Continuous functions are dense in $L^2$ of this compactly supported probability law, and identify finite signed measures. Hence the same bound holds on $S-T$ in $L^2$. We obtain
$$
             \mathbb E_*(S^2+T^2)
                 \le C M/b^2 + 2 z''_*/z_* .                     \tag{4}
$$
This argument uses a limit of bounded variables. An estimate against bounded tests with a small absolute error would not by itself bound the full prelimit squared score.

In the thermal list with weights $\lambda^s/z(s)$ on the positive spectrum, the nonnegative variable $X=-s\log\lambda$ satisfies
$$
        \Pr(X>u)\le \min(1,\exp(M-u/2))
$$
by $z(s/2)\le z(B)$. Thus $\mathbb E X^2\le C M^2$ and $z''_*/z_*\le C M^2/P^2$. Finally $D\int V(L_j-L)$ tends on this extraction to
$$
                 j\,\mathbb E_* V(S-z'_*/z_*).
$$
This follows again by Taylor expansion with $w$ fixed for each individual comparison. By (3), (4) and Cauchy–Schwarz it gives (1). A sequence violating uniformity of the absolute remainder would admit the same extraction, which proves the stated uniformity.
