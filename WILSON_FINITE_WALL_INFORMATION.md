# Conditional information on a finite segment of the stationary Wilson cylinder

28 December 2026 · Finite regulator identity and inequalities · [Klein affinity](WILSON_KLEIN_AFFINITY.md) · [Wall law](WILSON_WALL_CONDITIONING.md) · [Local estimate](WILSON_LOCAL_WALL_INFORMATION.md)

## 1. The padding can be dropped from the information bound

Use a periodic spatial box with even longitudinal period and the ordinary Perron transfer $T$ on one spatial slice. Work in the full Wilson path law, including temporal links. In its stationary time cylinder let $X,Y$ be the complete spatial cuts at times $0,l$ for $l>0$ in ticks. Let $W$ consist of the links tangential to the two longitudinal reflection planes, **only over the closed interval $[0,l]$**, including their temporal links. Write $X',Y'$ for the cuts with the wall links omitted. Define
$$
                  D_l=I_{\rm stat}(X';Y'\mid W).
$$
This is the usual average conditional mutual information in nats. Omitting the wall links ensures all variables in densities are disjoint.

Let $F_l$ be the affinity of the stationary two cuts and the same pair with just the second cut reflected. If $k\ge l$ and $n$ ticks make one scaled unit, then
$$
        \boxed{\displaystyle
          J(2k/n,B)\ \ge\ F_l^2\ \ge\ \exp(-2D_l).}                 \tag{1}
$$
Here $J$ is the neutral reflected trace in ordinary Perron units. No spectral gap is assumed.

For a proof use the [free-end law](WILSON_WALL_CONDITIONING.md) with padding $h$. Denote by $W^-,W^+$ the additional recorded links strictly outside the central record on the left and right, including the extra incident temporal links. The joint conditional density of $W^-,W^+$ given the central history factors into a kernel from $X$ and a kernel from $Y$. This is the temporal Markov property with no claim of independence between the two spatial halves at the ends of the central interval. In particular
$$
 \begin{aligned}
  I_h(X';Y'\mid W)
   &=I_h((W^-,X');(W^+,Y')\mid W)\\
   &\ge I_h(X';Y'\mid W,W^-,W^+)\\
   &=2\,\mathbb E_h I_{W,W^-,W^+}.
 \end{aligned}                                                     \tag{2}
$$
The first identity uses the separate kernels after conditioning on $W$, since $X$ and $Y$ are recovered by restoring the specified links. For the inequality, the chain rule also gives the three nonnegative terms $I(W^-;W^+\mid W)$, $I(W^-;Y'\mid W,W^+)$ and $I(X';W^+\mid W,W^-)$. For the last identity the full record with the free outer ends gives exactly two independent copies of one conditional arm. Here $I_{W,W^-,W^+}$ is the information in that arm.

At each fixed regulator the density on the central interval converges uniformly to the stationary one. Indeed $T^h1$ converges in norm to a positive multiple of the Perron function. One last continuous bounded kernel application gives uniform convergence. The limiting central density is strictly positive on its compact field space, so marginal densities and all four entropy integrals for the left side of (2) converge. Combine (2) with [the affinity inequality and Jensen](WILSON_KLEIN_AFFINITY.md#3-exponential-tolerance):
$$
     F_l\ge\limsup_h \mathbb E_h e^{-2I_{W,W^-,W^+}}
                         \ge e^{-D_l}.
$$
This proves (1). It uses the finite segment in the stationary law, with no boundary condition imposed on the interior part of either selected slice.

## 2. Baseline before the wall record

At the same regulator,
$$
         I_{\rm stat}(X';Y')\le I_{\rm stat}(X;Y)
                 \le\log\operatorname{Tr} T^{2l}.                 \tag{3}
$$
The first step is data processing. For the second, if $p_l$ is the density of the pair relative to the two stationary marginals, Jensen in that pair law gives
$$
        \int p_l\log p_l\le\log\int p_l^2
             =\log\operatorname{Tr}T^{2l}
$$
by the Hilbert–Schmidt formula for the conjugate Markov operator. This step uses the ordinary, unprojected trace.

The additional cost from conditioning is not controlled by (3) alone. The [local chain argument](WILSON_LOCAL_WALL_INFORMATION.md) controls precisely this difference.

## 3. Periodic alternative at the measured lag

There is also an exact thermal version at period $2l$. In the ordinary periodic path law the joint density of the **full** pair relative to two Haar measures is $T^l(X,Y)^2/\operatorname{Tr}T^{2l}$. Its affinity to the reflected pair is exactly $\operatorname{Tr}(R_y T^{2l})/\operatorname{Tr}T^{2l}$. This time condition on the two complete wall histories all the way round the circle. The arms are already independent and identical at fixed walls. The same square-root and information argument gives
$$
 \frac{\operatorname{Tr}(R_y T^{2l})}{\operatorname{Tr}T^{2l}}
           \ge\exp[-I_{\rm per}(X';Y'\mid W_{\rm per})].
$$
Here the left side uses the identity electric bit and the right uses the full circumference record. The stationary formulation (1) has the advantage that the information can be estimated at a much shorter lag than the desired closing.
