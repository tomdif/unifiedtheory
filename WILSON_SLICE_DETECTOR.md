# One link at each end of a Wilson slab detects the full transfer gap

23 December 2026 · Research proof for review · [Why visibility matters](WILSON_BLOCK_REFLECTION.md#5-keeping-the-time-reflection) · [Earlier periodic test](WILSON_SMALL_EXIT.md)

## 1. Statement

Use a finite periodic spatial cube, side at least three, and the four-dimensional $SU(2)$ Wilson transfer at any $b>0$, with the full gauge projection and without selecting an electric sector. Let $\lambda_0>\lambda_1>0$ be its first two distinct eigenvalues and $\gamma=\log(\lambda_0/\lambda_1)$. On an open slab of $n\ge1$ time steps use the same Wilson action on every plaquette, including full spatial weights at both ends. At both end slices insert the same positive factor
$$
       \exp\left\{\epsilon\sum_e W_e\cdot X_e\right\},
       \qquad W\in SU(2)^{E},\qquad \epsilon>0 ,
$$
where $X$ denotes that end's spatial links, $E$ the positive links of one slice, and $W\cdot X=\tau(W^\dagger X)$. Equivalently attach a spatial wall $W$ beyond each end with electric strength $\epsilon$ and integrate the vertical links. The first formula uses the gauge in which these extra vertical links equal one. The endpoint weights break symmetries on purpose.

Choose **one fixed link** $e_*$ in the cube and **one fixed unit imaginary quaternion** $u$. Write $F_W(X)=(u W_{e_*})\cdot X_{e_*}$. Let $C_n(W)$ be the covariance of $F_W$ at the two ends in this slab. Then
$$
 C_n(W)\ge0,\qquad
 \boxed{\displaystyle\lim_{n\to\infty}-\frac1n\log C_n(W)=\gamma
         \quad\text{for Haar-almost every }W.}                         \tag{1}
$$

One may restrict $W$ to any positive-measure set, including an arbitrarily small neighborhood of the flat wall. The arbitrary positive $\epsilon$ may depend on the lattice spacing and spatial size. Keep it fixed as $n$ grows on that lattice. Equation (1) holds simultaneously for any countable list of couplings and strengths on the same spatial lattice, by intersecting the full-measure sets.

There is a version using four partition functions with no derivatives. Fix any $g\in SU(2)$ other than $\pm1$ and define $W'$ by replacing just $W_{e_*}$ by $gW_{e_*}$. The angle of this change may be arbitrarily small. Let $Z_n(V,W)$ be the open integral with the two indicated walls. Then
$$
 B_n(W)=\log\frac{Z_n(W,W)Z_n(W',W')}{Z_n(W,W')Z_n(W',W)}
 \ge0,\qquad
 \boxed{\displaystyle\lim_{n\to\infty}-\frac1n\log B_n(W)=\gamma
         \quad\text{for Haar-almost every }W.}                         \tag{2}
$$

On a periodic spatial rectangle without full permutation symmetry, use the sum of the three tests, one chosen link of each orientation. The statement concerns the **decay rate**, with no uniform lower estimate on the visible amplitude. It does not assert any decay rate uniform in lattice spacing or spatial volume.

## 2. Transfer identity

Write
$$
 M(X)=\exp\big(\tfrac b2\sum_{p\ {\rm spatial}}\tau(X_p)\big),\quad
 v_W(X)=M(X)\exp\big(\epsilon\sum_e W_e\cdot X_e\big).
$$
In real product-Haar $L^2$ let $\Pi$ average the spatial site gauges and $D_t$ have kernel $\exp(t\sum_e X_e\cdot Y_e)$. An irrelevant scalar per tick can be fixed so that
$$
   T=M\Pi D_b\Pi M,\qquad Z_n(V,W)=\langle v_V,T^n v_W\rangle .
$$
Indeed $D_b$ commutes with $\Pi$ and the relative site rotations are exactly the temporal links. The two half magnetic factors from $v$ complete the end slice actions. Boundary insertions need not be gauge invariant before projection. If using the extra walls with integrated vertical links, read $F_W$ by differentiating the one electric plaquette attached to the selected wall link, divided by $\epsilon$. In temporal gauge on that layer this gives exactly the displayed function.

The continuous strictly positive kernel has a simple positive top eigenfunction $\phi_0$. The transfer is positive semidefinite. For any $t>0$ the operator $D_t$ is injective, including on gauge-invariant functions. Its one-link character multipliers after normalization are $I_{k+1}(t)/I_1(t)>0$ for every $k\ge0$ by [the single-link calculation](WILSON_GRAPH_EXCLUSION.md). Tensor products and completeness of matrix coefficients give the assertion. On the invariant subspace $T$ is therefore injective as well. There are nonconstant invariant functions on the cube, so $\lambda_1>0$. All statements concern nonzero eigenvalues.

For any bounded real $F$ on the end slice set $v=v_W$, $w=Fv$, and $a_i=\langle\phi_i,v\rangle$, $c_i=\langle\phi_i,w\rangle$ in a real eigenbasis of the nonzero spectrum with multiplicity. Then $a_0>0$, and
$$
 \operatorname{Cov}_n(F,F)
 =\frac{\sum_{i<j}(\lambda_i\lambda_j)^n(a_i c_j-a_j c_i)^2}
              {(\sum_i \lambda_i^n a_i^2)^2}.                        \tag{3}
$$
This is the two-vector Gram determinant of $T^{n/2}v,T^{n/2}w$, or follows by multiplying the absolutely convergent spectral sums. If for some $\lambda_1$ eigenvector the corresponding minor with index zero is nonzero, the covariance has a positive leading term of rate $\gamma$. An upper bound valid for every $W$ is
$$
   0\le\operatorname{Cov}_n(F,F)
    \le4\|F\|_\infty^2\|v\|^2 a_0^{-2}\,(\lambda_1/\lambda_0)^n .
$$
For this bound replace $F$ by $F-c_0/a_0$, drop the square of the resulting endpoint mean and use orthogonality to the top state in the numerator. No monotonicity of the covariance as a function of $n$ is needed.

## 3. Why generic arbitrarily weak fields suffice

For a real eigenfunction $\phi$ of positive eigenvalue below $\lambda_0$ define the ratio
$$
     r_\phi(W)=\frac{\langle\phi,v_W\rangle}{\langle\phi_0,v_W\rangle}
              =\frac{D_\epsilon(M\phi)(W)}{D_\epsilon(M\phi_0)(W)} .
$$
It is real analytic on the connected product of spheres, by differentiating the entire kernel on a compact domain. It is gauge invariant because the eigenfunctions are invariant. It cannot be constant for nonzero $\phi$, by injectivity of $D_\epsilon$ and strict positivity of $M$. These statements use the whole product of wall links as parameters even though the derivative below uses just one.

Let $\partial_{e,u}$ denote the variation $W_e\mapsto\exp(su)W_e$. Then for $F=F_W$
$$
       a_0 c_\phi-a_\phi c_0
                  =a_0^2\,\epsilon^{-1}\partial_{e_*,u}r_\phi(W).
                                                                    \tag{4}
$$
Some $\phi$ in the first excited eigenspace must have this derivative nonzero as a function. If it vanished identically for **every** such $\phi$, apply spatial translations and permutations, which act within this eigenspace, to obtain vanishing for the same direction at every link. Apply gauge rotations at the link's initial site. Invariance of each ratio transports the direction $u$ to every unit imaginary direction while $W$ still ranges over the full family. Hence all differentials of every such ratio vanish, contradicting nonconstancy. On a rectangle the same proof uses the three representative links. The zero set of a nonzero real analytic function has measure zero in the sphere charts. Equations (3)–(4) prove (1). The argument applies to each nonzero eigenspace below the vacuum and gives a common full-measure set by countability. A single test may project onto only part of a degenerate eigenspace.

For (2) take $w=v_{W'}$, so $F=v_{W'}/v_W$ is positive and depends on the one end link only. The minor is $a_0(W)a_0(W')\,[r_\phi(W')-r_\phi(W)]$. If every first excited ratio were invariant under the one change identically in $W$, the same symmetries would give invariance at every link under every conjugate of $g$. These conjugates generate a dense subgroup of $SU(2)$. For example the closure is normal and contains the nonconstant smooth curves $h(s)g h(s)^{-1}g^{-1}$ through identity. The tangent vectors so obtained and their rotations span the Lie algebra because $g$ is noncentral. The closure is therefore the whole group. Again this would make all ratios constant. The minor is nonzero almost everywhere for at least one $\phi$.

Now $e^{B_n}-1$ equals (3) divided by the square of the mean of $F$ at one end. That mean lies between $e^{-2\epsilon}$ and $e^{2\epsilon}$, with a positive limit. This proves (2). For either result, integration of the nonnegative test over any fixed positive-measure subset has the same exponential rate by (3) and compactness. One can also use any unbounded subsequence of times.

## 4. A finite-time estimate on the full excited trace

Take $\epsilon=b$, $s=n+2\ge3$, $m=|E|$, and let $K_s$ be the kernel of $T^s$. Define the unit vector and probability measure
$$
        q(W)=\frac{T^{n/2}v_W}{\|T^{n/2}v_W\|},\qquad
        \mu_s(dW)=\frac{K_s(W,W)}{Z_s}\,dW,\quad Z_s=\operatorname{Tr}T^s .
$$
Two exact identities are
$$
 \langle q(W),q(W')\rangle=\frac{K_s(W,W')}{\sqrt{K_s(W,W)K_s(W',W')}},
 \qquad \|D_h q(W)\|^2=b^2 C_n(W;h).                              \tag{5}
$$
Here $h_e$ are imaginary quaternions and the covariance uses
$F_{W,h}(X)=\sum_e(h_e W_e)\cdot X_e$. For the first formula, insert the two extra electric steps. In detail, $M(W)\Pi v_W$ is the kernel column of $T$ at $W$, and $T^{n/2}$ already projects, so the two factors $M$ cancel. For the second, differentiate the normalized vector. Squaring the component orthogonal to it gives exactly the covariance, including subtraction of the squared mean. The map $q$ is invariant under site gauges on $W$.

Take $W,W'$ independently from $\mu_s$ and write $Q=\langle q(W),q(W')\rangle$, $U(s)=\sum_{i>0}(\lambda_i/\lambda_0)^s$. Then
$$
 0<Q\le1,\qquad \mathbb E Q^2=\frac{Z_{2s}}{Z_s^2},\qquad
 \mathbb E Q\le\frac{1}{1+U(s)} .                                   \tag{6}
$$
The second moment follows by integration. For the mean, apply the operator bound $T^s\preceq\lambda_0^s I$ to the function $\sqrt{K_s(W,W)}$ of squared norm $Z_s$. Equivalently, the average of the rank-one projections onto $q(W)$ has the nonzero spectrum of $T^s/Z_s$.

One can join any gauge representatives of the endpoints by a piecewise smooth path $W(t)$, $0\le t\le1$, whose left velocities are $h_e(t)$. Then put
$$
 \Xi=b^2\,\mathbb E\left(\int_0^1\sqrt{C_n(W(t);h(t))}\,dt\right)^2 .
$$
The spherical angle $\arccos Q$ is bounded by this path length before the square and expectation. Thus
$$
        1-Z_{2s}/Z_s^2\le\Xi,\qquad
        \frac{U(s)}{1+U(s)}\le\Xi/2 .                              \tag{7}
$$
In the second bound one can replace $\Xi/2$ by $1-\cos(\min(\sqrt\Xi,\pi/2))$ by convexity of $\cos\sqrt x$ on $[0,\pi^2/4]$ and Jensen. A similar improvement for the first bound uses concavity of $\sin^2\sqrt x$ there.

Here is one explicit choice. Partition each column in the first coordinate into two nonempty intervals. Gauge the links internal to those intervals to one, independently on both walls, with independent Haar root frames on each interval. There are $k=m-V+2V/L$ remaining links for a cube of side $L$ and $V=L^3$ sites. Each such link joins distinct components, and hence has a Haar marginal given the original fields. Join all these links by simultaneous minimizing geodesics. Their squared angles have mean
$$
        d_2=\frac2\pi\int_0^\pi t^2\sin^2t\,dt=\pi^2/3-1/2 .
$$
No independence among the angles on a wall is needed. If $\Lambda=\sup_{W,\sum|h_e|^2=1} C_n(W;h)$ and $C_*=\sup_W C_n(W;e_*,u)$ then
$$
       \Xi\le b^2 d_2\min(k\Lambda,k^2 C_*).                         \tag{8}
$$
Use (5) and the triangle inequality in the second case, and use the symmetries from §3 for the common one-link bound. A path average in (7) can save much more than taking a supremum. The [soft reveal calculation](WILSON_SLICE_REVEAL.md) gives an alternative with only single-link covariances and no worst-case path estimate.

## 5. What even a very weak wall sees at finite time

Here is a less efficient estimate valid for every $\epsilon>0$, with fully explicit dependence on volume. Put
$$
 w_t=\int_{S^3}e^{t x_0}\,dx,\quad d_t=e^t/w_t,\quad l_t=e^{-t}/w_t,
 \qquad
 q_*=\inf_{k\ge0}\frac{I_{k+1}(\epsilon)/I_1(\epsilon)}
                           {(I_{k+1}(b)/I_1(b))^2}>0 .
$$
Indeed the [factorial estimates](WILSON_PIN_SEPARATION.md#1-a-character-that-distinguishes-the-conditionals) give divergence of the ratio at infinity. On a cube
$$
 \boxed{\displaystyle
 \int C_n(W;e_*,u)\,dW\ \ge\
 \frac{U(n+4)}{m\epsilon^2}
 \left(\frac{q_*^2 e^{-16b} l_\epsilon^4}{d_b^2 d_\epsilon^6}\right)^m .}  \tag{9}
$$

For this proof normalize $D_t$ by $w_t^m$, multiply $M$ by $e^{-bm/2}$, and use the corresponding rescaled $T,v$ and eigenvalues. The ratios and covariance are unchanged. Now $e^{-bm}\le M\le1$, $\lambda_0\ge e^{-2bm}$ by testing on constants, $\|v_W\|\le d_\epsilon^m$ and $T$ has kernel bounded by $d_b^m$. Hence $\|\phi_0\|_1\ge e^{-bm}d_b^{-m/2}$ by the Rayleigh identity, and $a_0(W)\ge(e^{-2b}l_\epsilon/\sqrt{d_b})^m$.

For $\psi=\phi_j-c\phi_0$, $j>0$, we have
$$
  \|D_\epsilon M\psi\|\ge q_*^m\|D_b^2 M\psi\|
   \ge q_*^m\frac{\|D_b M\psi\|^2}{\|M\psi\|}
   \ge q_*^m\lambda_j^2\|\psi\|.
$$
Use the character multipliers, Cauchy–Schwarz and $\|D_b M\psi\|\ge\|T\psi\|$ respectively. The product-Haar Poincaré inequality on the unit three-spheres has constant $1/3$ from the first spherical eigenvalue. Thus
$$
 \int|\nabla r_{\phi_j}|^2\ge 3\inf_c\int|r_{\phi_j}-c|^2
              \ge 3d_\epsilon^{-2m}q_*^{2m}\lambda_j^4 .
$$
Sum over eigenvectors with weights $(\lambda_j/\lambda_0)^n$. For each eigenspace the integrated sum is the same for every link and every one of three orthonormal directions by the symmetries in §3. Divide by $3m$ to retain the specified derivative. Keep only the pairs $0,j$ in (3), insert (4), bound its denominator after removing $\lambda_0^{2n}$ by $d_\epsilon^{4m}$, and use $\lambda_0^4\ge e^{-8bm}$. This proves (9).

## 6. Scope

An upper bound $C_{Lj}\le A e^{-cj}$ at unbounded $j$ on a positive-measure family of walls, or on its fixed normalized average, gives $\gamma\ge c/L$ by (1). The constant $A$ may grow with the spatial box and bare coupling. Thus one can first take long time on each fixed lattice. On a refining sequence with tick spacing $a$ and $La\le R$, a common $c>0$ gives a uniform lower bound $c/R$ in physical units. A [single-box trace test](WILSON_SMALL_EXIT.md#1-a-test-with-no-fitted-effective-action) instead uses fixed aspect ratios and (6)–(7). No such upper estimate along a refining trajectory is proved here. A continuum conclusion also requires the field construction and passage to its physical states.
