# A bounded two-replica test at the inverse-square diffusion scale

24 December 2026 AST · Proof for review · [Vertical contour](WILSON_VERTICAL_HODGE.md) · [Integer purity criterion](WILSON_FINITE_ENTROPY.md) · [Earlier electric interpolation](WILSON_SEAM_SCORE.md) · [Two-copy corners](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_clock.md)

## 1. One finite scalar statistic

Take two copies of the ordinary four-dimensional $SU(2)$ Wilson box at any $b>0$, with clock $2L$ and spatial sides $4L$, $L\ge1750$. Choose an integer width $1\le w<L$ such that $D=L-w\ge1024$. On two opposite seams of width $w$ sum separately over two ways to pass to the next pair of slices, straight or interchanged. Integrate each such slab, keeping its two endpoint cuts. The other two intervals each have $D$ ticks, kept in temporal gauge. Section 2 specifies the resulting law $\nu$ on a product of unit three-spheres. Let $F,G$ be the posterior mean signs (straight is $+1$) of the two seams given all the retained spatial links. They lie in $[-1,1]$, have mean zero and read disjoint sets of links.

Use the scalar diffusion $L_\nu=d^*d$ in $L^2(\nu)$ and put
$$
     \lambda=36b/D^2,\quad J=2b,\quad w_*=1+\lambda/J,\quad
     p=\lceil 2\log_2 D\rceil,\qquad P(z)=z^p T_{D-p-1}(z).
$$
Here $T_n$ denotes the first-kind Chebyshev polynomial. Set
$$
     R=\mathbf1_{(0,\lambda)}(L_\nu)
                             \frac{P(w_*-L_\nu/J)}{P(w_*)}.
$$
Use the multiplier only on the stated interval, so $R$ is a nonnegative contraction. A sufficient condition at this single finite size and actual bare coefficient is
$$
 \boxed{\displaystyle
       \langle F+G,R(F+G)\rangle-\langle F-G,R(F-G)\rangle\le1/10.}    \tag{1}
$$
It implies
$$
  \mathcal P_{2L}\ge0.94,\quad
  \gamma_b(M)\ge\frac{3}{160L},\qquad
  z_M(t)-1\le e^{-3t/(160L)}
                      \quad(M\ge4L,\ t\ge M/2).                       \tag{2}
$$
Here the gap and Perron-normalized trace include every electric sector of the original Wilson transfer. The cutoff in (1) has no logarithmic factor and the allowed squared weight has no volume prefactor. This is a sufficient test. Section 4 shows that a natural stronger variant fails for short seams. There is no verification of (1) yet in the refining regime.

## 2. Positive marginal and exact covariance

Let $K$ be the ordinary transfer including its two static half weights and gauge projection. Write $k(x,y)=K^w(x,y)$ for its positive kernel between single spatial cuts. For double cuts use
$$
  M_+(x,y)=k(x_1,y_1)k(x_2,y_2),\qquad
  M_-(x,y)=k(x_1,y_2)k(x_2,y_1).
$$
Give each seam the pointwise factor $(M_++M_-)/2$. The two remaining intervals carry two unprojected Wilson chains each, with $D$ steps and the usual spatial half weights at their ends. Thus the seams and intervals together supply the full static energies of all shared endpoint cuts. Normalize this product against product Haar to obtain $\nu$. Every factor is smooth and strictly positive. The temporal links on the unprojected intervals can equivalently be fixed to identity starting from the full Wilson integral, since they form a forest and the seam kernels absorb independent endpoint gauges. In transfer notation the commuting projections on the ends of each interval already occur in the seam factors.

The signs $\sigma,\tau$ have conditional product law with means $F,G$ given by $(M_+-M_-)/(M_++M_-)$ on the respective seams. The four unweighted corner integrals are $Z(2L)^2$ for either equal-sign choice and $Z(4L)$ for either unequal one, with spatial spectators unchanged. Indeed copy interchange commutes with the double transfer and its trace against $C\otimes C$ is $\operatorname{Tr} C^2$. Consequently $\mathbb E_\nu F=\mathbb E_\nu G=0$ and
$$
      \mathbb E_\nu FG=\mathbb E\sigma\tau
         =\frac{1-\mathcal P_{2L}}{1+\mathcal P_{2L}},\qquad
      \mathcal P_{2L}=\frac{Z(4L)}{Z(2L)^2}.                         \tag{3}
$$
The pointwise sum of the two corner kernels is essential for (3). The marginal uses neither an unknown vacuum kernel nor tuned mixing probabilities.

## 3. Applying the variance estimate

Give both endpoint cuts of the first seam position $D$ and those of the second position zero. On the remaining intervals use consecutive integer positions, reversing where required. All Hessian terms of either seam, including the mixed-copy terms of its logarithm and the full endpoint dependence of the integrated field, have zero change in position. On the unintegrated chains each spatial link has at most two temporal neighbors with mixed norm $\le b$ apiece because the coupling is bilinear. Hence [the hypothesis (1) of the vertical contour estimate](WILSON_VERTICAL_HODGE.md#1-estimate) holds with $J=2b$.

Equations (2)–(3) there give
$$
      \mathbb E_\nu FG\le
          \tfrac14\left(\langle F+G,R(F+G)\rangle
                          -\langle F-G,R(F-G)\rangle\right)
            + B_{D,p}\|F\|_2\|G\|_2 .                              \tag{4}
$$
For $D\ge1024$ one has $p+1\le(22/1024)D$ since $(2\log_2 D+2)/D$ decreases there. Also
$$
       \operatorname{arcosh} w_*=2\operatorname{arsinh}(3/D)
                    \ge (6/D)(1-3/(2D^2)).
$$
For the inequality integrate $(1+x^2)^{-1/2}\ge1-x^2/2$. Thus $(D-p-1)\operatorname{arcosh} w_*>5.87$. By $2^p\ge D^2$ one has $A_{D,p}\le1/250$, and $\cosh(5.87)>176$ by its positive Taylor series. Consequently (1), (3) and (4) imply
$$
       \frac{1-\mathcal P_{2L}}{1+\mathcal P_{2L}}
           \le\frac1{40}+\frac{1+1/250}{176}
                           <\frac3{97}=\frac{1-0.94}{1+0.94}.
$$
Use the row for $n=2L\ge3500$ in [the finite entropy theorem](WILSON_FINITE_ENTROPY.md#1-statement) to obtain (2). At $L\ge2048$ one can for example use $D=\lfloor L/2\rfloor$, so the posterior signs use slab widths of order the spatial period.

A sufficient variant for (1) is $\|\mathbf1_{(0,\lambda)}(L_\nu)(F+G)\|^2\le1/10$. It also suffices that $\langle F+G,e^{-L_\nu/\lambda}(F+G)\rangle\le1/(10e)$ by comparison of the scalar multipliers. The signed criterion allows much more cancellation.


## 4. A short seam has a spurious slow variable

For $w=1$ at every fixed $b>0$ let $V=(4L)^3$. Then as $L\to\infty$,
$$
   \mathbb E_\nu(1-F^2)\le C_b e^{-c_b V},\qquad
             \langle F,L_\nu F\rangle\le C_b V e^{-c_b V},          \tag{5}
$$
and likewise for $G$. In particular the sufficient **unsigned** variant at the end of §3 fails even in a proven massive lattice regime. We include the proof because a macroscopic choice of wiring can make a diffusion slow regardless of the physical gap.

Restore the Haar temporal links on the two seams, leaving all other temporal links in the prescribed gauge. Work conditionally on both signs and the restored links. On the first seam choose a deterministic collection of at least $c V$ separated elementary spatial squares of one orientation. For instance take bases on a grid of spacing four. In each square use all four edges in both copies on both sides, sixteen links. No spatial plaquette can meet two selected blocks. Further condition on every other spatial link on the cylinder pair. The selected blocks are now independent. For a selected square denote the normalized traces of its two lower and two upper plaquettes by $X_1,X_2,Y_1,Y_2$. Let $a$ be the product of the **nonseam** Boltzmann factors touching the block, counting each plaquette just once, including full endpoint static weights. This is measurable from the retained links alone in the chosen gauge. The other seam does not touch this block. There is $K_b<\infty$ with $K_b^{-1}\le a\le K_b$, since at most a bounded number of faces is involved.

The retained statistic
$$
                            H=a^{-1}(X_1-X_2)(Y_1-Y_2)
$$
has $|H|\le4 K_b$. Multiplying the conditional density by $a^{-1}$ leaves only the chosen crossing interactions on these slots. With these interactions alone the two lower copies are independent product Haar on the square. Given the lower links, the upper ones are matched according to the wiring, transported by the fixed seam gauges and multiplied independently by central noises of density proportional to $e^{b\chi}$. Here central means conjugation invariant. Their quaternion mean is $r_b I$ with $r_b>0$ by pairing opposite real parts. It follows by multiplication and cancellation of the site gauges around the square that the conditional mean of each upper trace is $r_b^4$ times its matching lower trace. Under Haar $\mathbb E X_i=0$ and $\mathbb E X_i^2=1/4$. The signed conditional expectation of the statistic therefore satisfies
$$
                   \sigma\mathbb E(H\mid\text{fixed data})
                              \ge r_b^4/(2 K_b) .
$$
The factor $1/K_b$ accounts for the ratio of the crossing-only normalizer to the full block normalizer. This lower bound holds at every conditioning. The sign of the sum of the $H$ over the selected blocks estimates $\sigma$ with error probability $\le C_b e^{-c_b V}$ by the bounded independent sum inequality and integration of the fixed data. Since $F$ is the least-square predictor using all retained data, $\mathbb E(1-F^2)=\mathbb E(\sigma-F)^2$ is at most four times that error probability.

For the second part of (5) use
$$
           dF=(1-F^2)\,d\log(M_+/M_-)/2 .
$$
Static factors cancel. The norm of each link derivative of either crossing log integral is at most $b$, by conditioning on its one incident electric face there. There are $12V$ such slots. This proves (5) by the first estimate.

With $U_\pm=F\pm G$ we obtain
$$
  \|U_\pm\|_2^2=2\pm2\mathbb E FG+O_b(e^{-c_b V}),\qquad
  \|\mathbf1_{[\lambda,\infty)}(L_\nu)U_\pm\|^2
                         \le C_b V e^{-c_b V}/\lambda.              \tag{6}
$$
Both means vanish. In particular the low projection of $U_+$ in the unsigned variant has squared norm at least $2-o(1)$ by (3). This argument also gives the leading low **weighted** value. On $1\le z\le w_*$,
$$
   0\le P'(z)/P(w_*)\le p+(D-p-1)^2
$$
by $T_n'(\cosh a)/T_n(\cosh a)=n\tanh(n a)/\sinh a\le n^2$. Thus the difference between $\|U_\pm\|_2^2$ and $\langle U_\pm,RU_\pm\rangle$ is bounded by $(1/\lambda+D^2/J)\langle U_\pm,L_\nu U_\pm\rangle$, which vanishes exponentially here. The two terms in (1) may individually be of order one while their difference is very small.

The mechanism in (5) uses one tick and a fixed $b$. It supplies no such conclusion for $w$ proportional to $L$. A proof using the signed test must bound a difference of two low spectral weights or find a choice of longer slabs with small individual weights. The contour estimate establishes the sufficient condition, and leaves its infrared input open.


The [finite replay](scripts/wilson_vertical_hodge.py) checks all four corners, the two posterior means and the correlation for 52 exact positive-kernel examples. At $D=1024$ it gives $B_{D,20}<0.005626$, hence purity $>0.94056$ under (1). See the [record](data/wilson_vertical_hodge.json) and [algebra checks](UnifiedTheory/Audit/WilsonVerticalHodge.lean). No Wilson spectral input has been inferred from those examples.
