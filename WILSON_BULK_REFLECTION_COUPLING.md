# Matching the bulk of two time bands under reflection

28 December 2026 · Finite-lattice construction under an ordinary trace bound · [Ring estimate](WILSON_SEPARATED_RING_INFORMATION.md) · [Assignment affinity](WILSON_KLEIN_AFFINITY.md) · [Strip repair](WILSON_REFLECTION_STRIP_REPAIR.md)

## 1. Arrangement

Use an ordinary Wilson four-torus of lengths $(1,1,B,3T)$ in coordinates $(u,v,y,x)$, in units of $r$. Take an even integer $T$, a dyadic integer $B$, and compatible fine meshes with $n$ ticks per unit. The following concrete choices have ample slack for the comparisons. Fix $d\ge0$ and take a large threshold $Q$:
$$
       a_*=64(d+1),\quad B=2^{\lceil a_*\log_2 Q\rceil},\quad
       \delta=Q^{-d},\quad T=2\lceil QB/(2\delta)\rceil,\quad
       w=\lceil Q^{d+6}\rceil .
$$
Only in the geometric repair will we require $r$ to be a sufficiently large multiple of 16 in physical units. Write $R$ for the reflection $y\mapsto-y$, with the usual reversal on normal links. Use the compact ordinary rectangular estimates at fixed shapes with
$$
                   P=1+Y(1/8;1,1,1)\le C Q^4 .
$$
All constants below can depend on $d,C$. Estimates are on sufficiently fine meshes for the fixed parameters.

Let $W$ record the two complete tangential walls at $y=0,B/2$, including all time links there. Let $X,Y$ now denote the two records in the closed time bands of radius 5 at $x=0,3T/2$, respectively, keeping only links with **both endpoints** in the band and both at $y$ distance at least $w$ from either wall. We seek a pair of fields under which the two $X$ records agree and the two $Y$ records agree after reflection of one. Either field separately will have a controlled likelihood cost against the full periodic probability $\mu$.

## 2. Two ordinary information bounds

For $I(X;Y)$, the two occupied time bands have gaps $3T/2-10\ge T$. The spatial aspect is $B$. For $I((X,Y);W)$ read along $y$, using two single wall slices and two arm intervals of length $B/2-2w$ separated from the walls by four gaps of length $w$. The spatial aspect is now $3T$. The [two ring bounds](WILSON_SEPARATED_RING_INFORMATION.md#2-unconditional-information) and the chain rule give
$$
 \begin{aligned}
   I(X;Y)&\le C_1 P(1+\log B),\\
   I((X,Y);W)&\le C_1 P(1+\log w+T/w),\\
   I(X;Y\mid W)&\le C_2 P(1+\log B+T/w)=o(B).
 \end{aligned}                                                       \tag{1}
$$
In the last step $P T/w=O(B/Q)$. The information on the last line is averaged over $W$. In particular this argument has no cost proportional to the number of unobserved fine links near a wall.

## 3. Two independent arms

Given $W$, the open arms are independent and have identical laws when identified by $R$. Every plaquette is either on a wall or uses off-wall links of just one arm. The wall data are pointwise unchanged by the reflection. Let $q$ be the conditional one-arm joint density of its two records $(a,c)$ relative to the product of its two marginals. For the other arm write $(b,d')$. Comparing the conditional law of $(X,Y)$ with that of $(X,RY)$ interchanges $c,d'$. With $H=\sqrt q$ viewed as an integral kernel between the two marginal spaces, the affinity is
$$
          \int H(a,c) H(b,d') H(a,d') H(b,c)
                        =\operatorname{Tr}[(H H^*)^2]
                        \ge \left(\int H\right)^4
                        \ge \exp(-2 I_{\rm arm}) .
$$
Use product marginal measures throughout. The first inequality tests the largest singular value against the two constants and the last uses Jensen under the joint law. At a fixed wall, $2 I_{\rm arm}$ is exactly the conditional mutual information for the two-arm records at that wall. Averaging, applying Jensen and forgetting $W$ gives unconditional affinity $F\ge \exp[-I(X;Y\mid W)]$.

For two normalized densities $p,p'$ the mass $z=\int\min(p,p')$ satisfies $F^2\le z(2-z)$ by Cauchy–Schwarz with their maximum. Use this common part for the two band laws, undo the second reflection on its $Y$ record, then extend both fields by the true conditional laws under $\mu$. After division by $z$ this gives a **probability** on a pair of entire fine fields $U^0,U^1$ with
$$
    \boxed{\displaystyle
      X^0=X^1,\qquad Y^0=R Y^1,\qquad
      \mathcal L(U^\alpha)\le e^{m_0}\mu,\quad
      m_0=\log 2+2 I(X;Y\mid W)=o(B).}                              \tag{2}
$$
This is a bound on each marginal. A product bound on the pair would be inappropriate for exact equality of continuous records. The walls need not agree. The strips near them have deliberately been left open on both bands. Closing these strips costs an additional estimate.

