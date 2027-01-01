# Conditional Gaussian domination on one Wilson crossing

27 December 2026 · Proof for review · [One-slice method](WILSON_SLICE_CURVATURE.md) · [Unsigned bound](WILSON_FACE_LAPLACE_ORDER.md) · [Application to planes](WILSON_CURVATURE_FORM_BOUND.md)

## 1. What is conditioned on

Use the four-dimensional $SU(2)$ Wilson law on a rectangular periodic lattice with periods at least two, positive coefficient $b$ and normalized Haar. Choose any axis as time and one time step. Gauge the time links on this step to identity, leaving arbitrary closing rotations on another step. The transverse links of the first and second slices are $X_e,Y_e$ in the common frame. Equivalently keep the first slice unchanged and parallel transport the second-slice links by the intervening time links. Write
$$
                      F_e=\operatorname{Im}(Y_e X_e^{-1})\in\mathbb R^3.
$$
This is the imaginary part of the oriented face starting on the first slice with a time edge. Fix any deterministic list $A$ of transverse slots on the crossing, with complement $B$.

For the untested slots $e\in B$ introduce real four-dimensional independent standard normal vectors $\zeta_e$, independent of the field, and put
$$
                Z_e=\frac{X_e+Y_e}{2}+\frac{\zeta_e}{2\sqrt b}.
                                                                         \tag{1}
$$
At any desired subset of those slots use the unit quaternions $\widehat Z_e=Z_e/|Z_e|$ with arbitrary null-set convention. These are **auxiliaries**, not blocked fields at a new scale. The result is that the **whole** list of tested imaginary curvatures is conditionally sub-Gaussian,
$$
        \boxed{\displaystyle
  \mathbb E\left[\exp\left(\sum_{e\in A} a_e\cdot F_e\right)
                     \,\middle|\, Z_B\right]
                \le \exp\left(\frac1{2b}\sum_{e\in A}|a_e|^2\right).} \tag{2}
$$
The $a_e$ are arbitrary real three-vectors and may be chosen measurably using all of $Z_B$. No penalty depends on the length of paths made of $\widehat Z$ or on the number of slots. The assertion does not allow arbitrary conditioning on $X_B$.

For each untested link separately we have, with an absolute constant $C$,
$$
                 \mathbb E e^{b|\widehat Z_e-X_e|^2/C}\le 2.           \tag{3}
$$
In fact $|\widehat Z_e-X_e|\le2|Z_e-X_e|\le |Y_e-X_e|+|\zeta_e|/\sqrt b$. Use the ordinary face estimate of [the Laplace inequality](WILSON_FACE_LAPLACE_ORDER.md#1-bound) with $|Y_e-X_e|^2=2S_e$ and the Gaussian moment. No independence between repeated applications of (2) to different crossings is needed below.

## 2. The midpoint integral keeps positivity

After integrating other slices, the joint density of the two slices is proportional to
$$
         H(X,Y)\prod_e K(X_e,Y_e),\qquad
 K(x,y)=e^{-b|x-y|^2/2}=e^{b(\operatorname{Re}(yx^{-1})-1)}
$$
where $H$ is a nonnegative continuous positive semidefinite kernel. To recall why, write $M$ for multiplication by the positive spatial half-weight, $T=M K^{\otimes} M$ and $\Pi$ for gauge averaging on the slice. The product kernel $K^{\otimes}$ is positive semidefinite by the exponential power series of the real inner product. It commutes with vertex rotations as does the half-weight. For a time period $p\ge2$ leave the chosen step unprojected, using the common frame and retaining the closing projection. Thus $H$ is the kernel of $M T^{p-1}\Pi M$, positive by commutation of $\Pi$, and pointwise nonnegative by the original integral. This is the [one-slice positivity argument](WILSON_SLICE_CURVATURE.md#2-a-sign-in-the-even-moments-of-a-kernel).

For $e\in B$, multiply the joint density by the normal density of (1). The identity
$$
             \tfrac12|x-y|^2+2|z-(x+y)/2|^2=|z-x|^2+|z-y|^2
$$
splits the crossing factor into separate weights on the two sides. For fixed $z$ let $l_z(X_B)=\prod_{e\in B}e^{-b|z_e-X_e|^2}$. Integrate out both lists $X_B,Y_B$. The remaining density conditional on $z$ is proportional to
$$
                 H_z(X_A,Y_A)\prod_{e\in A}K(X_e,Y_e),
$$
with $H_z$ the integral of $H$ against $l_z(X_B)l_z(Y_B)$. It is pointwise nonnegative and positive semidefinite. For the second property test the original operator with $f(X_A)l_z(X_B)$. This step would fail in general with different prescribed values of the untested coordinates on the two sides.

## 3. Twisting a positive convolution

At a single remaining slot put $s=\sqrt{b^2+|a|^2}$, $R=(b-a)/s$ in scalar plus imaginary quaternion notation. For $u=yx^{-1}$ one has $b\operatorname{Re}u+a\cdot\operatorname{Im}u=s\operatorname{Re}(Ru)$. It follows that
$$
           K(x,y)e^{a\cdot\operatorname{Im}u}
            \le e^{s-b} K(x,R y),\qquad s-b\le |a|^2/(2b).
$$
For the product over $A$ we may use these pointwise inequalities since $H_z\ge0$. It remains to show that the integrated rotated kernel is at most the unrotated one.

On the Hilbert space of the $A$ links let $C=K^{\otimes A}$. A rotation of all second arguments replaces $C$ by $C U$ for a unitary product of left translations $U$ commuting with $C$, since $K(Rx,Ry)=K(x,y)$. Hence
$$
 \big|\operatorname{Tr}(H_z C U)\big|
     =\big|\operatorname{Tr}(C^{1/2} H_z C^{1/2} U)\big|
     \le \operatorname{Tr}(C^{1/2}H_z C^{1/2})
     =\operatorname{Tr}(H_z C).
$$
Indeed $C$ is trace class by its positive Gaussian expansion (the traces sum to the integral of its diagonal), $H_z$ is a bounded positive operator and the middle inequality follows in a positive eigenbasis. The traces are the two integrals since $H_z$ is symmetric. Dividing by the positive unrotated integral proves (2), even with the sharper exponent $\sum_{e\in A}(s_e-b)$. One can take the inequalities simultaneously by first using rational vectors and continuity.

The mechanism is that the rotations used for the **tested** links may depend on all the auxiliary **untested** ones. For example one may take the adjoint of any parallel transport using only the latter, or a matrix defined by inversion of a covariant operator formed from them. This is useful for controlling curvature against a configuration-dependent vector field via an operator norm, where substituting a vector depending on the tested curvatures into (2) directly would be invalid.
