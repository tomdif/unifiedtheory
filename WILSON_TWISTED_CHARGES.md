# The small-box spectrum in nonzero magnetic flux

26 December 2026 · Conditional proof for review · [Twisted traces and sectors](WILSON_TWISTED_TRACE_LIMIT.md) · [Short rectangles with all center backgrounds](WILSON_TWISTED_SHORT_BOXES.md) · [Analytic spectral products](WILSON_REAL_SHAPE_LEVELS.md)

## 1. The list and a splitting estimate

Assume the estimates of the first two links. Use $sX$ for the spatial periods in physical units, time $sL$, and $\beta=\kappa\log_2(1/s)$ with $\kappa=11\log2/(3\pi^2)$. Let $M$ be a nonzero alternating spatial matrix over $\mathbb F_2$, with kernel $\{0,m\}$. For electric flux $e\in\mathbb F_2^3$ let $r_{m,e,j}$ denote the ordered entries of [the projected trace (2)](WILSON_TWISTED_TRACE_LIMIT.md#1-statement) evaluated at $sX$. Put
$$
 \Theta_m(X)=\sum_{0\ne\rho\in m^\perp} C_\rho(X),\qquad
 w_{e,j}=e^{-\Theta_m(X)} r_{m,e,j}^{\,s},\qquad
 T_e(L)=\sum_j w_{e,j}^{\,L} .
$$
All quantities involving $s$ are taken **after** the limit along the refinement prescription. The subtraction by $\Theta_m$ is common to all electric sectors. We use indices starting at zero and allow zero entries at infinity.

For $s\downarrow0$ and at fixed $X$ the list of $-\log w_{e,j}$ converges entrywise with multiplicities to the following list of oscillator energies. For each
$$
      0\ne\rho\in m^\perp,\quad j\in\mathbb Z^3,\quad p\in\{1,2\},
$$
choose an occupation number $n_{\rho jp}\in\mathbb Z_{\ge0}$, of finite total sum. Include the energy
$$
     \mathsf E(n)=2\pi\sum_{\rho,j,p} n_{\rho jp}\,|(j+\rho/2)/X|
      \quad\text{exactly when}\quad
     \sum_{\rho,j,p} n_{\rho jp}\rho=Me\quad(\bmod 2).                \tag{1}
$$
In particular there is a single lowest state of energy tending to zero in each of the sectors $0,m$ and a gap bounded away from zero in these $s$ units from that pair to the remaining spectrum. Every other sector has limiting minimum $\pi|(Me)/X|$, of multiplicity $2\cdot2^{|Me|_1}$ using the representatives with entries zero and one.

For each fixed number of entries the paired lists for $e$ and $e+m$ agree up to $O(e^{-c\beta})$ for some $c>0$. For the two leading entries we get both bounds
$$
   \boxed{\displaystyle
      e^{-C\beta}\le s\log\frac{r_{m,0,0}}{r_{m,m,0}}
                         \le e^{-c\beta} .}                           \tag{2}
$$
Here and below constants can depend on a compact positive set of $X$ and a compact interval of $u$. This bounds the **dimensionless** splitting by powers of the small spatial scale. The constants do not determine the power or even which side of one the power is on. The two levels are in different electric sectors on a twisted small torus. These conclusions give no infinite-volume neutral mass.

## 2. Projection without a loss in the multiplicities

Let $a$ denote the temporal bits and use $F_{M,a}$ from [the short rectangles](WILSON_TWISTED_SHORT_BOXES.md#1-two-ranks-two-different-bounds). In rank two, $a=Mv$ with $v$ taken modulo $\{0,m\}$. The row space of $\omega$ consists of $(\rho,v\cdot\rho)$ with $\rho\in m^\perp$. Consequently (1) of that calculation gives
$$
 e^{-L\Theta_m} F_{M,Mv}
  =2\prod_{0\ne\rho\in m^\perp}\prod_{j\in\mathbb Z^3}
    (1-(-1)^{v\cdot\rho} e^{-2\pi L|(j+\rho/2)/X|})^{-2}
                                         (1+O(\beta^{-c})).
$$
Expand the absolutely convergent product using two copies of each geometric series. The Fourier weight for the projection is $(-1)^{v\cdot Me}/8$. The four choices of $v$ contribute four precisely at the parity in (1) and zero otherwise. Since $2\cdot4/8=1$, every accepted array occurs once. The four rank-four terms tend to zero. Thus $T_e(L)$ converges to $\sum_{n\ {\rm accepted}} e^{-L\mathsf E(n)}$ at each positive clock.

The clock at $L/2$ bounds the tails of the decreasing power sums at $L$ uniformly. For example $w_{e,J}^{L/2}\le T_e(L/2)/(J+1)$, and the tail starting at $J$ at clock $L$ is bounded by this times $T_e(L/2)$. Extract along any subsequence, then use successive largest-root recovery from the integer powers to identify the entire limit. This proves the list assertion. The same proof with $X$ varying to a limit gives uniformity on compact sets for each fixed entry, since only boundedly many oscillator arrays can occur in a bounded energy window there.

For $Me\ne0$, sum the column vectors $2j+\rho$ of the occupied oscillators with multiplicities. Their sum is congruent to $Me$ modulo two. The triangle inequality in the norm $|\,\cdot\,/X|$ bounds the energy below by $\pi|(Me)/X|$. Equality requires the sum to have components zero or $\pm1$ with precisely the indicated support. All occupied vectors must be positively collinear, so any component of magnitude one in the sum shows there is only one occupied vector. This gives the multiplicity stated above. For zero parity the empty array is unique and every nonempty array costs at least $\pi/\max X_i$. In particular for all small $s$ the two entries $w_{0,0},w_{m,0}$ tend to one, with all other entries at most $e^{-g}$ for some uniform $g>0$. Transfer positivity gives $w_{0,0}\ge w_{m,0}$.

## 3. From a finite range of powers to exponentially close levels

The exact difference of projected traces is
$$
    T_e(L)-T_{e+m}(L)
       =\tfrac14 e^{-L\Theta_m}
           \sum_{a\cdot m=1}(-1)^{a\cdot e} F_{M,a}(s,X,L).           \tag{3}
$$
In particular all four terms have positive signs at $e=0$. The upper estimate for rank four gives $|T_e(l)-T_{e+m}(l)|\le e^{-c_1\beta}$ at all integers $1\le l\le D=\lfloor c_0\beta/\log\beta\rfloor$ after decreasing $c_1$, since $D=o(\beta)$.

A direct estimate just at $D$ using the next-state gap would lose a logarithm in the exponent. Instead form
$$
                  P_e(z)=\prod_j(1-z w_{e,j}).
$$
We have $T_e(1)\le C$ uniformly, so each coefficient of degree $k$ has magnitude at most $C^k/k!$. For $|z|\le r<\min(1/2,1/(2C))$, expand $\log P_e=-\sum_{l\ge1} T_e(l)z^l/l$. The difference of the two logarithms through degree $D$ has norm at most $C' e^{-c_1\beta}$ on this small disk. Exponentiating the two truncations recovers the true coefficients through degree $D$, and the truncations are uniformly bounded there. By Cauchy's formula the differences of coefficients of degrees $k\le D$ are at most $C' r^{-k} e^{-c_1\beta}$. On every fixed disk of radius $R$ their sum with powers of $z$ is $O_R(e^{-c_1\beta+O_R(D)})$. The remaining sum is at most
$$
            2\sum_{k>D}(CR)^k/k!
                 \le \exp[-D\log D+O_R(D)]=e^{-(c_0+o(1))\beta}.
$$
Hence $\sup_{|z|\le R}|P_e(z)-P_{e+m}(z)|\le e^{-c_2\beta}$ for some $c_2>0$.

For details of the zero comparison fix $R>1$ with all the desired reciprocal entries of both lists inside $R/2$ for small $s$, using §2. There are at most $J=\lceil2RC\rceil$ zeros of either product in $|z|\le2R$. All factors of $P_e$ belonging to zeros outside $2R$ have product of modulus at least $e^{-2RC}$ on $|z|\le R$. At distance at least $h$ from the remaining zeros, the product is therefore at least $e^{-2RC}(h/(2R))^J$. Choose $h=e^{-c_2\beta/(2J)}$ and draw the union of disks of radius between $h$ and $2h$ about the zeros of $P_e$ inside $2R$, choosing a common generic radius. Every connected component meeting $|z|\le R/2$ lies inside $R$ for large $\beta$. On its boundary the difference of products is strictly smaller than $|P_e|$. Rouché's theorem gives equal counts in that component. Outside all disks in $|z|\le R/2$ the same strict inequality excludes other zeros of $P_{e+m}$. The component diameters are at most $4Jh$ and all zeros are real and positive. Matching in order proves the asserted exponential estimate, including in degenerate clusters. The upper bound in (2) follows.

For the lower bound it is important that the power difference is a sum of **positive** terms at $e=0$. We next exhibit a contribution at a much longer clock than $D$.

## 4. A lower integral with a single change of closing

We claim for every $\eta>0$ there exists $B_\eta<\infty$ such that for any fixed $K\ge1$, $L=K\beta$, all $a\cdot m=1$ and all sufficiently small $s$ depending on $K,\eta$,
$$
              \log F_{M,a}(s,X,L)
               \ \ge\ L\Theta_m(X)-\eta L-B_\eta\beta .              \tag{4}
$$
The independence of $B_\eta$ from $K$ is crucial. Crude bounded-price estimates on the entire cylinder would cost $O_K(\beta\log\beta)$ and would not suffice.

### 4.1 A long Gaussian chart at fixed spatial size

Take a fixed sufficiently large $R_0$, $k=\lceil\log_2(R_0/s)\rceil$, and $R_*=2^k s\in[R_0,2R_0)$. First round all lengths down to multiples of $2^{-k}$ and use $X',L'$ for the resulting ratios to $s$. Thus $|X'-X|+|L'-L|=O(1/R_0)$. As in [the short-box estimate §2](WILSON_TWISTED_SHORT_BOXES.md#2-normalization-and-a-bound-before-division-by-a-twisted-integral), $N_i=R_*X'_i$ range over a fixed finite set, $S=R_*L'$, $W=N_1N_2N_3S$, $b\to t_k=\beta+O(\log\beta)$ as $n\to\infty$ at fixed $s$. All $o(1)$ below are as $\beta\to\infty$ after this passage and may depend on the fixed $R_0,K$.

Use just one flat chart for $(M,0)$, with spatial seam holonomies $h_i$ constant in time and trivial time links. Restrict $A\in\ker D_R^*$ to $\|A\|_\infty\le\epsilon=b^{-1/2+1/50}$. The three characters all have nonzero spatial part, hence $D_R^*D_R$ and the transverse Hessian are bounded below by $c_{R_0}>0$ uniformly in $S$. No temporal small divisor is present.

Here are details ensuring that this chart can be used with $W$ growing linearly in $L$.

* If two such fields are gauge equivalent, the gauge at each spatial base on each slice lies within $C_{R_0}\epsilon$ of one of the two central elements by the two spatial holonomies. Propagate on the spatial tree. The time links are all within $C\epsilon$ of identity in these coordinates, so the chosen sign is common across time. Remove that sign. The remaining gauge has a log of maximum norm $\le C_{R_0}\epsilon$. In link log coordinates the derivative of the gauge-times-transverse map differs from the derivative at zero by $O_{R_0}(\epsilon)$ in Euclidean operator norm on this whole maximum-norm ball, by bounded incidence. Integration along the segment between the two parameter values and the lower singular bound give injectivity. The argument does not require a small Euclidean norm over the cylinder. The log Jacobian change is $O_{R_0}(W\epsilon)$.
* The Gaussian on the transverse space has component variances at most $C_{R_0}/b$. The loss in Gaussian probability from the restriction is at most $C W e^{-c_{R_0} b\epsilon^2}=o(1)$ by the union bound. The choice $L=K\beta$ is used here. In the regular exponent all face chords are $O(\epsilon)$. The bound on the three derivatives of the positive reference per site, the three-insertion difference and the lower-order terms give an error bounded by
  $$
               C W(b\epsilon^3+\epsilon^2+b^{1-P})=o(L).
  $$
  This is an error in **log**. Its absolute size need not tend to zero. All exponent and Jacobian errors per unit $L$ vanish at fixed $R_0$.
* For this one chart the main integral with probability Haar has factor $1/2$ in place of $2$ in [the transverse formula (9)](WILSON_TWISTED_SHORT_BOXES.md#4-the-transverse-integral-in-rank-two). The determinant computation (10) there is valid for $L'$ arbitrarily large, with the stated $O((1+L')/R_*^2)$ error. The thermal products have log $o(1)$ since $\rho\ne0$ in each color.

Write $I_{\rm chart}$ for the integral of the regular $(M,0)$ density on this restricted chart. These estimates prove, with $P_j$ as in that calculation,
$$
        \log I_{\rm chart}\ \ge\
             W P_j+L'\Theta_m(X')-C(1+L')/R_0^2-o(L)-C.             \tag{5}
$$
The constants on $1/R_0^2$ can be chosen uniformly for $R_0$ large by the Fourier estimates. The potentially large $R_0$ dependence of the chart constants is confined to the $o(L)$ term.

### 4.2 Fitting the temporal twist at the closing

For the spatial seam values $h_i$ define commuting isometries of the unit 3-sphere by
$$
                   q\longmapsto (-1)^{a_i} h_i^{-1}q h_i .
$$
They commute since the commutators of the $h_i$ are central. There is a Lipschitz map $G:\mathbb R^3\to S^3$ equivariant under these isometries for unit translations. To construct it, choose a value at the origin, paths on the three basic edges joining the prescribed values, disks on one basic square of each type bounding the prescribed loops, then extend the boundary sphere of the cube. Opposite faces are prescribed by equivariance. The extensions exist since $S^3$ is connected and has $\pi_1=\pi_2=0$. For a direct Lipschitz version, at each extension the Lipschitz image of a boundary of dimension at most two misses a point of $S^3$ by the dimension bound. Use stereographic coordinates from such a point, cone the compact boundary data linearly inside the cell and return to the sphere. A finite number of choices suffices for all the discrete holonomies and signs.

Set $G_x=G((x_i/N_i)_i)$ on spatial representatives. For a spatial edge $xy$ in direction $i$, let $\sigma_{xy}=(-1)^{a_i}$ on an $i$-seam crossing and $+1$ otherwise. Then
$$
            \|G_x R_{xy}-\sigma_{xy} R_{xy}G_y\|
                                             \le C/R_0.               \tag{6}
$$
For a crossing use the equivariant extension of $G_y$ just beyond the box, and $R_{xy}=h_i$. For the other edges this is the ordinary Lipschitz estimate.

Leave every link of a configuration in the chart alone except for the closing temporal links. In its gauge coordinates replace those temporal links by caps of radius $c'/R_0$ about $G_x$, then restore the gauge, using the endpoints of each temporal edge. With the additional signs at the closing, each changed signed face chord is at most $C/R_0+C\epsilon$ by (6). All other chords are unchanged. Choose $R_0$ large enough for the fixed small-chord domain. The change in the regular log density is bounded in magnitude by $C_{R_0}(1+b)$ uniformly in $S$. Indeed all ordinary face insertions and path transports in an anchor word missing the changed layer on the cover are identical in a common lift there. At distance $d$ from the closest copy of the closing, terms that can see the change cost at most $C(1+b)e^{-cd}$ per anchor by the regular word estimates for $A_j,D_j$. Equivalently take the sign seams at the closing in both evaluations, so that every path of range less than this distance reads the same lifted links up to endpoint gauge. Summing the tails in time costs a constant times the spatial volume. For the regular $f$ one may also use its total $O(W b^{1-P})=o(L)$ bound, adding this error separately.

This replacement gives an integral lower bound without having to invert the map from old to changed links. Freeze the nonclosing links. For every allowed completion in the chart there is a product of new caps of conditional Haar mass at least $e^{-C_{R_0}}$ on which the new regular density is at least the old density times $e^{-C_{R_0}(1+b)-o(L)}$. Thus the conditional integral over **all** new closing links is at least this multiple, including cap mass, of the old density at each such completion. Average the inequality over the old completions with their original Haar probability and integrate the frozen links. This proves
$$
               I_{M,a}\ge I_{\rm chart}\,
                                    e^{-C_{R_0}(1+b)-o(L)}.           \tag{7}
$$
No cost proportional to $bL$ was used.

### 4.3 Cancelling the volume and rounding back

Apply the first inequality of (4) and the bulk comparison (5) of [the short-box result](WILSON_TWISTED_SHORT_BOXES.md#2-normalization-and-a-bound-before-division-by-a-twisted-integral) to (5)–(7) above. The fixed-size price in the log comparison is at most $C R_0^4 e^{-cR_0}L+o(L)$ since every spatial period is at least a fixed multiple of $R_0$. The bulk error is $o(L)$ at fixed $R_0$. Therefore after taking the limit on this grid,
$$
  \log F_{M,a}(s,X',L')\ \ge\
      L'\Theta_m(X')-C(R_0^{-2}+R_0^4e^{-cR_0})L
                     -C_{R_0}\beta-o(L) .
$$
Now increase each length to its original value in [the return inequality (11)](WILSON_TWISTED_SHORT_BOXES.md#6-two-choices-of-stop-and-passage-to-arbitrary-lengths). In an axis with $t<t'$ take $r=t/2$ and solve for the later log. The multiplication of the previous lower bound is by $1+O(1/R_0)$ and the subtracted term is $O((L+\log\beta)/R_0)$ by the ordinary log bound (6) there. The change of $L'\Theta_m(X')$ is $O((1+L)/R_0)$ by the convergent spatial series. Absorb the multipliers of $C_{R_0}\beta$ into a larger constant depending only on $R_0$ and the fixed compact sets. Choose $R_0$ large in terms of $\eta$, then absorb $o(L)$ at any fixed $K$. This proves (4).

## 5. Isolating the two lowest levels

Choose $\eta<g/8$ with $g$ from §2. Fix $K$ sufficiently large that $B_\eta/K<g/8$. At $L=K\beta$ the exact positive sum (3) and (4) give
$$
        T_0(L)-T_m(L)\ge e^{-gL/4}.
$$
The sum of all remaining terms of either sector after removing its first entry is at most $C e^{-g(L-1)}$ by §2 and the clock at one. Hence
$$
 \tfrac12 e^{-gL/4}\le w_{0,0}^L-w_{m,0}^L
         =w_{0,0}^L(1-e^{-L\Delta})\le e^{o(L)}L\Delta ,
 \qquad
 \Delta=\log(w_{0,0}/w_{m,0}) .
$$
This gives the lower bound in (2). In particular the top is simple on every sufficiently small magnetic box with shape in a fixed compact set, including nondyadic lengths. The comparison uses the original transfer sector identities only at the entrance and exit. The auxiliary terminal law is not assumed to have transfer positivity.

## 6. What changes with zero magnetic flux

For $M=0$ and $X=\mathbf1$ all seven nontrivial temporal insertions have bounded positive limits by the rank-two result. For fixed $L>0$ the trace of each electric projection before the $\Theta_m$ normalization is therefore
$$
   \tfrac18 F_0(s,\mathbf1,L)+O(1).
$$
In particular the neutral purity deficit at clocks $L=1/2$ and $1$ tends to one, with complement
$$
       \frac{8 A(1)}{A(1/2)^2\,\beta^{3/2}\log\beta}(1+o(1)).
$$
The vacuum term cancels in the ratio. This excludes the small-deficit [neutral test](WILSON_NEUTRAL_PURITY.md) in this shrinking-box regime. A continuation to large physical sizes would need information beyond these oscillator and splitting estimates.

