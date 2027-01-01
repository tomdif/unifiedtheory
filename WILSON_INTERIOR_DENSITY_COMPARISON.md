# A conditional Gaussian upper comparison on polynomial Wilson tiles

27 December 2026 (New York) · Proof for review · [Fixed interior calculation](WILSON_INTERIOR_GAUSSIAN_MODES.md) · [Harmonic part](WILSON_HARMONIC_DRIFT.md)

## 1. Conditional law and frames

Take $B=\sqrt b=1/h$, $s=\lfloor B^{1/100}\rfloor$, $A=B^{10^{-9}}$. In the homogeneous four-dimensional Wilson law work with a cube $\Omega=[-4s,4s]^4$ on an embedded lift. Its free links $F$ have at least one strictly interior endpoint. Condition on all others. Only faces of $\Omega$ involve free links. As in [the fixed calculation §2](WILSON_INTERIOR_GAUSSIAN_MODES.md#2-fixing-a-local-frame), fix a tree on the boundary and complete it by an interior forest rooted there. Use a boundary tree of depth $O(s)$, for example breadth first from a corner, and for the forest run from each interior site down the first axis to the negative face. The boundary graph has diameter $O(s)$ since a site on a face can first follow it to a corner and then travel the cube edges. Use the gauge that makes all these tree links identity, with root rotation identity. On the section the nonforest free links have product Haar reference before inserting the action. The boundary rotations are fixed by the exterior alone.

Use log coordinates $U_e=\exp(h y_e)$ in the section, with zero coordinates on the tree. Suppose on the boundary links $\max |y_e|\le C_0 s^2 A$, with $C_0$ fixed sufficiently large. Write
$$
                    \mathscr D=\{\max_{e\in F}|y_e|\le s^9\}
$$
using the principal logs in the section. For every event $E$ in these coordinates the conditional probability obeys
$$
     \boxed{\displaystyle
     \Pr_{\rm W}(E\cap\mathscr D\mid U_{F^c})
                      \le(1+C B^{-1/2})\Pr_{\rm G}(E).}               \tag{1}
$$
Here $\Pr_{\rm G}$ is the real affine Gaussian on the unrestricted nonforest coordinates, of density proportional to
$$
                     \exp\big(-\tfrac12\sum_{p\subset\Omega}
                                                    |(d_1 y)_p|^2\big)
$$
with the same boundary and tree coordinates. In particular the comparison is multiplicative on small probabilities. We will not require a uniform conditional probability bound for $\mathscr D^c$.

## 2. The actual sample usually meets the coordinate conditions

On any polynomial list of these cubes, simultaneously with [overwhelming probability](WILSON_UNIFORM_PATH_GAUGE.md#1-a-polynomial-range-of-lengths), every face chord is at most $C h A$ by [the face Laplace bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound) and a union bound. This implies both the boundary condition and $\mathscr D$. Indeed in the tree gauge a remaining link is a loop word of length $O(s)$. Sort its signed unit steps by axis and cancel collinear backtracking. Each exchange uses a square in the cube and there are $O(s^2)$ exchanges. To keep the word inside the cube use stable sorting preserving the order of steps within each axis. Every intermediate coordinate is a partial sum in that axis of the original word. Each exchange costs at most the face chord by the invariance of chord distance under multiplication and inversion. Thus every link chord in this frame is at most $C h s^2 A$, and the log estimate follows. This reasoning is unconditional. All the conditional uses of (1) may first restrict to boundary data satisfying the stated bound.

## 3. The size of the Gaussian in the chart

On the linear section with zero boundary, if $d_1 y=0$ every internal link vanishes by the same loop reduction, so the Dirichlet quadratic is positive definite. More quantitatively, on that section
$$
                 |y_e|\le C s^2\|d_1 y\|_2                         \tag{2}
$$
in the **unnormalized** counting norms, by summing the corresponding signed face values along at most $C s^2$ elementary moves. For the given boundary the Gaussian mean $y^0$ minimizes the cost. Setting the internal free links to zero is a trial with curl norm at most $C s^4 A$, since there are $O(s^4)$ faces and each term is bounded by $C s^2 A$. Subtract this trial, apply (2), and use the minimizing inequality. The internal mean is bounded by $C s^6 A$ in maximum norm. The standard deviation of each scalar internal coordinate is at most $C s^2$ by (2) applied to the inverse quadratic form, or the variational formula for that diagonal covariance. Consequently $\Pr_{\rm G}(\mathscr D^c)\le C s^4 e^{-c s^{14}}$ for sufficiently large $B$.

## 4. Density comparison and the curl covariance

On $\mathscr D$ use the expansion of the four exponentials about identity. The price $b(1-\operatorname{Re}U_p)$ differs from $\frac12|(d_1 y)_p|^2$ by at most $C h s^{27}$ by the cubic Taylor remainder. The log Haar Jacobian after removing constant factors is the sum of $2\log(\sin(h|y_e|)/(h|y_e|))$, bounded in absolute value by $C h^2 s^{22}$ in total. Thus the density relative error before normalizing, after constant factors are removed, is at most
$$
                     e^{C(h s^{31}+h^2 s^{22})}-1
                                    \le C' B^{-1/2}.
$$
Lower bound the full Wilson normalizer by its integral on $\mathscr D$, and use the Gaussian tail from §3. This proves (1) for arbitrary measurable events. In this frame on $\mathscr D$ the scaled face imaginary parts differ from $d_1 y$ pointwise by $O(h s^{18})$.

Write $H=d_1 y^0$ and $Z^0=d_1(y-y^0)$. The Gaussian center $H$ is closed and co-closed in the interior. Closedness follows from $d_2d_1=0$. Variations of all free links give co-closedness, since zero-boundary gradients can bring any variation into the linear forest section without changing the curl. Hence each component is scalar harmonic on the central region, by the identity $d_1 d_1^*+d_2^*d_2=\Delta$ there. The random field $Z^0$ is centered with covariance in each independent color the orthogonal projection $P_F$ onto curls of free link variations. This follows by the linear change to the curl image with constant Jacobian.

Let $P_\infty$ be the infinite curl projection. Then as operators on faces extended by zero, $0\preceq P_F\preceq P_\infty$, and for faces with bases in $[-2s,2s]^4$
$$
                   |(P_\infty-P_F)_{p p'}|\le C s^{-2}.              \tag{3}
$$
For the last estimate take $T_F=(d_1|_F)^*(d_1|_F)$ and $k=\lfloor s/10\rfloor$. The positive lower approximation
$$
             (d_1|_F)L_k(T_F)(d_1|_F)^*\preceq P_F,
          \qquad L_k(t)=\tfrac1{16}\sum_{j<k}(1-t/16)^j
$$
uses $0\le T_F\le16 I$ by zero extension and the Fourier curl symbol. On central entries this polynomial equals the corresponding full lattice polynomial since no path of its range reaches the omitted links. Its infinite symbol is $(1-(1-w/16)^k)P_\infty(p)$ in frequency notation with $w=\sum_i(2-2\cos p_i)$. The error on each diagonal is bounded by $\int (1-w/16)^k\,dp\le C k^{-2}$ by $w\ge c|p|^2$ on the four-dimensional frequency cube, with probability normalization. Positivity of the difference and Cauchy give (3). This estimate holds for all permitted boundary data.
