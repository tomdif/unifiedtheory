# A spatial Poincaré inequality controls one step of Wilson time

29 December 2026 · Finite inequality for review · [Bridge test](WILSON_BRIDGE_STIFFNESS.md) · [Prediction test](WILSON_MIDPOINT_PREDICTION.md) · [Calibration](WILSON_PINNED_GAUSSIAN_PROFILE.md)

## 1. Two different end weights are allowed

Take a spatial slice of $M$ links of $SU(2)$ represented by unit quaternions, with product Haar. Transport the second slice to the first by the intervening time links. For $b>0$ suppose that, given data $I$, the two fields have density
$$
             p_I(x,y)=c_I h_I(x)k_I(y)\exp(-b|x-y|^2/2).          \tag{1}
$$
The coefficient of the temporal plaquette half trace is $b$. Use positive integrable weights on the compact product, invariant under vertex gauges. This is the exact Wilson law in the interior of a time bridge with the two end fields given. All other steps on each side integrate into one factor each, including the spatial half weights. In taking the common frame on this one step, spatial gauge averaging on the other steps leaves both factors invariant. A pin may be used on a time circle to cut it into a bridge. The two fields are generally **not** exchangeable. On a circle without any pin one cannot simply assume (1).

Use the Euclidean metric on $\mathbb R^{4M}$, and put
$$
       M_0=(X+Y)/2,\qquad M_u=M_0+\sqrt{u/(4b)}\,W_1,
       \quad 0\le u<1
$$
with independent standard real Gaussian noise. The main choice is $u=0$. Write $V(H)=\mathbb E\operatorname{Var}(H\mid I)$. Suppose for smooth bounded invariant $H=H(M_u,I)$, $|H|\le1$, with bounded first derivatives in the midpoint,
$$
       V(H)\ \le\ \kappa^{-1}\mathbb E|\nabla H|^2+\epsilon ,
                    \qquad \kappa>0,\quad\epsilon\ge0.              \tag{2}
$$
The cost is a sum over spatial coordinates. This integrated bound allows dependence on every given pin. The invariance on the midpoint is under simultaneous vertex rotations, linear orthogonal maps on the quaternion coordinates. One can also require independent spatial gauge invariance on pin data if the joint model has that symmetry and the readings use it. No pin derivative is taken.

For any real invariant $|f(X,I)|\le1$ let $p(Y,I)=\mathbb E[f\mid Y,I]$. Then
$$
       \boxed{\displaystyle
       V(p)\le q V(f)+(1-q)\epsilon,\qquad
              q=\left(1+\frac{(1-u)\kappa}{2b}\right)^{-2}.}      \tag{3}
$$
Thus an additive error is charged only in proportion to the contraction. The bound remains valid if (2) is tested just on the smoothed observations in §2. No comparison of ground states is involved.

## 2. The two projections and the sharp constant

Extend $M_u$ to $Z=M_u+\sigma W_2$ with $\sigma^2=(1-u)/(4b)$ and fresh standard Gaussian $W_2$. As in [the Gaussian midpoint identity](WILSON_MIDPOINT_DOMINATION.md#2-the-midpoint-integral-keeps-positivity),
$$
       |x-y|^2/2+2|z-(x+y)/2|^2=|z-x|^2+|z-y|^2.
$$
Consequently $X,Y$ are independent given $(Z,I)$. Put $g(Z,I)=\mathbb E[f\mid Z,I]$ and
$$
    G(m,I)=\mathbb E_{W_2}g(m+\sigma W_2,I).
$$
This is the only test needed in (2). The original bounded $f$ need not be smooth. These new readings are invariant by change of variable, and $G$ is smooth with bounded derivatives for each finite dimension and mesh. In the following norm calculations subtract the mean conditional on $I$ from all four readings. This does not change the gradient and (2) is used on the uncentered bounded reading.

Write $A=V(f), B=V(p), C=V(g), R=V(G)$. We have
$$
      \langle g,f\rangle=C,\qquad \langle g,p\rangle=B,\qquad
      \langle f,p\rangle=B,\qquad A\ge C\ge B .
$$
Indeed $\mathbb E[g\mid Y,I]=p$ by the independence. The orthogonal projection of $g$ onto $(X,Y,W_1,I)$ is $G(M_u,I)$. The two orthogonal readings $p,f-p$ lie in that space. At $A>B$ their contributions imply
$$
       R\ge B+\frac{(C-B)^2}{A-B}.                                 \tag{4}
$$
The second projection is onto first Gaussian coordinates. Conditional on $M_u,I$, the vector of coefficients of $g$ against $W_2$ is $\sigma\nabla G$. Bessel's inequality gives
$$
             \sigma^2\mathbb E|\nabla G|^2\le C-R .               \tag{5}
$$
Let $r=\sigma^2\kappa$. Equations (2), (4) and (5) imply, with $x=C-B$ and $d=A-B$,
$$
 r(B-\epsilon)\le x-(1+r)x^2/d
         =\frac{d}{4(1+r)}
                 -\frac{(2(1+r)x-d)^2}{4(1+r)d}.
$$
This is (3) since $1+4r(1+r)=(1+2r)^2$. If $A=B$, then $C=R=B$ by projection onto $p$ and contraction, so (2) and (5) force $B\le\epsilon$. All the arguments can use the integrated scalar products, even if the conditional constants at some pins are poor. With zero error one can extend the homogeneous bound to square integrable tests by truncation.

## 3. A finite spatial transfer and its higher levels

On a fixed spatial torus take the [symmetric Wilson transfer](WILSON_CLOCK_SPIN_FLOW.md#1-a-closed-scalar-test) with temporal coefficient $b>0$, spatial coefficient $s\ge0$, and normalized Perron vector $\psi$. With $D_s$ multiplication by the spatial half weight, use (1) with $h=k=D_s\psi$ and no pins. The common marginal is $\psi^2$. Conditioning from one side to the other is multiplication by $\psi$, followed by transfer in Perron units, then division by $\psi$. Restrict to spatially gauge-invariant tests. Thus if (2) holds with $\epsilon=0$, each eigenvalue $\lambda$ below the Perron level in Perron units satisfies
$$
          -\log\lambda\ \ge\
                \log\left(1+(1-u)\kappa/(2b)\right).               \tag{6}
$$
The transfer is positive semidefinite by the exponential series on the unit sphere and conjugation by $D_s$. Its kernel on the unprojected space is strictly positive. The unique positive Perron state is invariant and the spatial projection commutes with the transfer. This justifies the use of the same state before and after projection.

In fact write $\kappa_j$ for the infimum, over $j$-dimensional subspaces of smooth bounded centered invariant midpoint readings with bounded derivatives, of the largest Rayleigh quotient $\mathbb E|\nabla H|^2/\|H\|^2$. List the nontrivial physical transfer eigenvalues in decreasing order with multiplicities. For any $\lambda_j>0$, (6) holds with $\lambda_j,\kappa_j$. On the span of the first $j$ corresponding eigenfunctions in stationary coordinates the map $f\mapsto G$ is linear and injective by $R\ge B\ge\lambda_j^2 A$. These functions are bounded by compactness, kernel continuity and strict positivity of $\psi$. The proof of (3) on each individual vector with $\kappa=\mathbb E|\nabla G|^2/R$ and zero error gives the required upper bound on the Rayleigh quotient throughout the image. A zero quotient already satisfies that bound. This argument needs no assertion about eigenfunction regularity for a midpoint diffusion at the boundary.

For $u=0$ one can use a round-gradient inequality on the actual two slices in the common frame. A function of their midpoint has
$$
       |\nabla_X G|^2+|\nabla_Y G|^2\le |\nabla G|^2/2
$$
by the two tangent projections. Thus a constant $\kappa_{XY}$ with this round cost gives $\kappa=2\kappa_{XY}$. The midpoint readings use **diagonal** gauge invariance. Independent gauge invariance of tests on the two slices would be too restrictive here.

## 4. An exact stronger form of the gradient cost

In (5) one can replace the left side by
$$
        \sum_{l\ge1}\frac{\sigma^{2l}}{l!}
                         \mathbb E\|\nabla^l G\|_{\rm HS}^2 .       \tag{7}
$$
This gives equality by the orthogonal Hermite expansion of the bounded reading in $W_2$ at fixed $M_u,I$. Differentiating the Gaussian kernel gives each coefficient including for merely bounded measurable $g$, and the tensor factorial counts repeated coordinates. Thus one can use (2) on $G$ with the gradient cost enlarged to (7) divided by $\sigma^2$, or a finite truncation. Only additions with nonnegative signs are used. This can be useful if a loss arises at short spatial wavelengths.

At a physical resolution of $D$ ticks per unit, (6) would use a midpoint constant of order $b/D$. It does not alone identify the stationary spectral limits with the selected fields. [The bridge argument](WILSON_BRIDGE_STIFFNESS.md) works directly on the refining periodic cubes. The estimates of that size for those Wilson distributions are open.
