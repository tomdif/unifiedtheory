# Two opposite vertices for angular Wilson variables

27 December 2026 · Proof for review · [Octahedral matrix](WILSON_OCTAHEDRAL_FACE_CHART.md) · [Density proof](WILSON_STAR_DENSITY_ENVELOPE.md) · [Use for derivatives](WILSON_LOCAL_PLAQUETTE_LIFT.md)

## 1. Statement

Work on the original periodic or stationary four-dimensional $SU(2)$ Wilson lattice, with spatial periods at least three and time period at least two when periodic. Put $h=(1+b)^{-1/2}$. For a spatial face $f$ let
$$
     r_f=h^{-1}\arccos\operatorname{Re}H_f,\qquad
                d_f=h^{-1}|\operatorname{Im}H_f| .
$$
Away from central holonomy $r_f$ is smooth. Centrality has probability zero by a single-link conditioning. For a vertex $x$ the scaled derivative $h D$ of all twelve $r$'s at its incident spatial links has rows
$$
    \mathbf b_e\otimes n_e^{\mathsf T},\qquad
                n_e=\operatorname{Im} H_e/|\operatorname{Im} H_e|,
$$
in the outward frames, with holonomy based at $x$. This follows by the chain rule in [the local matrix (1)](WILSON_OCTAHEDRAL_FACE_CHART.md#1-a-local-map-with-more-link-components-than-faces). Write $\sigma_x$ for the smallest row singular value of this $12$ by $18$ matrix.

Choose opposite corners $x,y$ of $f$ and put $S_f=\max(\sigma_x,\sigma_y)$. Write $U_f$ for the union of the two lists of incident spatial faces. Uniformly in $b$ and the periods, for $0\le a<8$ and $0\le p<3$,
$$
            \boxed{\displaystyle
            \mathbb E\left[S_f^{-a}
                  \left(1+\sum_{e\in U_f}d_e^{-p}\right)\right]
                      \le C_{a,p}.}                                   \tag{1}
$$
In particular both inverse costs needed to differentiate a local right inverse are integrable **together** with $a=4$, $p=2$. Separate moment bounds followed by a single Hölder inequality would lose this conclusion.

## 2. An angular estimate on a single octahedron

For independent uniform directions $n_e$ on $S^2$, write $\sigma=s((n_e))$ as in [the Gaussian proof](WILSON_GAUSSIAN_OCTAHEDRON.md). Then for $0<u\le1$,
$$
           \mathbb P(\sigma\le u)\le C u^4(1+|\log u|)^{11}.            \tag{2}
$$
It is enough to use the same net argument with one additional restriction. Normalize the near relation so its largest coefficient is one. At an endpoint of that edge, the unit vector with coefficient one must be canceled up to an error at most $\sqrt{12}u$ by the other three. Thus for small $u$ some second coefficient has absolute value at least $1/6$. Adjoin independent three-dimensional Gaussian radii to the directions. With fixed positive probability all are in $[1,2]$. Dividing the coefficients by these radii and again normalizing the largest entry produces a relation on the Gaussian rows with a second entry of size at least $1/12$, residual at most $2\sqrt{12}u$, and bounded Gaussian list.

In [the dyadic sum](WILSON_GAUSSIAN_OCTAHEDRON.md#3-probability-for-a-fixed-vector-and-summation), take $\delta=2^{-L}$ comparable to $u$ and use the changed constant in the residual. After rounding, all but a fixed number of the $L$ levels contain at least two edges. The sum of the exponents is at least $4L-C$ by (2) there. There are at most $(L+1)^{11}$ label lists per pivot, proving (2). The same bound holds if any one direction is fixed and the other eleven independent uniform. Indeed a joint rotation of the directions preserves $\sigma$, so the conditional probability is the same at every fixed value of that direction.

## 3. Twenty-two movable holonomies

The two stars have just $f$ in common. Each of the other 22 faces has a link in no other face in $U_f$. Here are finite details including the seams. Translate and relabel so $x=0$, $y=e_1+e_2$. At $x$ the following upper triangle lists the numbers of such exclusive links, in order $+1,+2,+3,-1,-2,-3$, using a dash for a forbidden pair. The entries are lower bounds for all periods at least three.
$$
 \begin{array}{c|ccccc}
   &+2&+3&-1&-2&-3\\\hline
  +1&0&1&-&1&1\\
  +2& &1&1&-&1\\
  +3& & &2&2&-\\
  -1& & & &2&2\\
  -2& & & & &2
 \end{array}
$$
To reproduce the table, at $z=0,e_1+e_2$ take the unordered edge sets of each square with vertices $z,z+i,z+i+j,z+j$ for two signed unit directions on different axes, reducing coordinates modulo three. Merge the common square, count occurrences of every unordered edge, then count edges of multiplicity one in each square. The other star follows by the reflection interchanging $x,y$. For larger periods the only coordinates used are $-1,0,1,2$ and only the identification of $-1$ with $2$ can be lost, so no new collisions are possible. The 23 squares were distinct already at period three.

Choose one exclusive link per noncommon face. Condition on all remaining links, in particular on the four links of $f$. In these coordinates the 22 full holonomies based at their respective stars are independent Haar under the **reference product measure** before Wilson weighting. Each chosen link occurs once in the indicated holonomy and in none of the others. The directions of $f$ at the two bases are now fixed, with no need for a relation between them.

For an arbitrarily small fixed $\epsilon>0$ there is a nonnegative conditioning variable $K$ such that the conditional law of the 22 holonomies is dominated by
$$
      C_\epsilon K \prod_{e\ne f}
                h^{-3}\exp(-\epsilon |1-H_e|^2/h^2)\,dH_e ,
       \qquad
      K=\mathbb E\!\left[\exp\!\left(2\epsilon h^{-2}
                 \sum_{e\ne f}|1-H_e|^2\right)
                         \ \middle|\ \text{remaining links}\right].    \tag{3}
$$
All sums and products here are within $U_f$. Indeed use the conditional neighborhood inequality in [the density proof](WILSON_STAR_DENSITY_ENVELOPE.md#1-a-smoothing-inequality-on-the-outer-links) before averaging over the exterior. In that neighborhood the sum of squared distances from identity is at least half the sum at the center minus $C h^2$. Use this estimate in the conditional exponential moment. For any fixed finite $q$ one can choose $\epsilon$ sufficiently small that $\|K\|_q\le C_q$ by conditional Jensen and the [simultaneous Wilson moment bound](WILSON_FACE_LAPLACE_ORDER.md). For small $b$ use compactness. This conclusion is also valid in stationary time as in the density proof.

## 4. Separate radial and angular integrals

In each one-face measure on the right of (3) the direction is independent uniform, the total mass is bounded by $C_\epsilon$, and insertion of $d_e^{-p}$ costs at most $C_{\epsilon,p}$ for $p<3$. Indeed the radial integral uses $h^{-3}\sin^2\theta\,d\theta$ and the insertion $(h/\sin\theta)^p$. At the identity use Gaussian decay on scale $h$, and on the other half use $e^{-c\epsilon/h^2}$ and integrability of $\sin^{2-p}\theta$ at $\pi$. The single-face marginal density has the same upper bound with constants independent of the exterior after averaging, by [the same smoothing inequality](WILSON_STAR_DENSITY_ENVELOPE.md). In particular $\mathbb E d_f^{-p}\le C_p$ for $p<3$.

In the dominating conditional product, the two lists of eleven random directions are independent. By (2) their two small singular value events together cost at most $C u^8(1+|\log u|)^{22}$. Integration gives the negative moments of $S_f$ through every order $a<8$, uniformly over both fixed directions. The radial calculation permits each $d_e^{-p}$ with $e\ne f$ in this same integral. The remaining bound after conditioning is $C_{a,p,\epsilon}K(1+d_f^{-p})$. Choose $q>1$ sufficiently large that $p q/(q-1)<3$, then choose $\epsilon$ in (3) for that $q$ and use Hölder. This proves (1).
