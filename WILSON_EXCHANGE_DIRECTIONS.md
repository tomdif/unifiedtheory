# Two independent copies and an exact angular cost

29 December 2026 (New York) · Proof for review · [Application to a Wilson bridge](WILSON_EXCHANGE_STIFFNESS.md) · [Slow exchange at weak coupling](WILSON_EXCHANGE_OVERLAP.md) · [Checks](scripts/wilson_exchange_direction_checks.py)

## 1. Conditioning on the sums

Let $\mu$ be a smooth strictly positive probability on a finite list of unit quaternions $X_i$, invariant under vertex gauge transformations. There may be several spatial fields sharing the same frame, so parallel copies of a link are allowed. The ends of each link are distinct vertices with independent gauge actions. A gauge at either endpoint multiplies every relevant link on the corresponding side. The argument can be used conditionally on data $I$ that leave these symmetries intact.

For two independent draws $X,Y$ given $I$ write
$$
 S_i=(X_i+Y_i)/2,\qquad D_i=(X_i-Y_i)/2,\qquad
 r_i=(1-|S_i|^2)^{1/2},\qquad D_i=r_i n_i .
$$
Almost surely $0<|S_i|<1$ and $n_i$ is in the unit two-sphere of $S_i^\perp\subset\mathbb R^4$. Under product Haar, conditional on the sums, these directions have product uniform law by orthogonal invariance. For a density $h_I$ relative to product Haar, the conditional law $\nu_{I,S}$ has density proportional to
$$
                  h_I(S+rn)\, h_I(S-rn).                            \tag{1}
$$
It is invariant under simultaneous reversal of every $n_i$, which exchanges the two copies. For any real invariant function $f$ put
$$
              A_f(n)=\frac{f(S+rn)-f(S-rn)}{\sqrt2}.
$$
The arguments $I,S$ are suppressed. By oddness the conditional mean of $A_f$ vanishes. By independence,
$$
        \mathbb E_S\operatorname{Var}_{\nu_{I,S}} A_f
                  =\operatorname{Var}_{\mu_I} f .                   \tag{2}
$$

## 2. A factor of three without a dimension or volume loss

Use unit round metrics on the two-spheres and on the original three-spheres. For smooth invariant $f$, for each link separately,
$$
         \boxed{\displaystyle
          \mathbb E|\nabla_{n_i}A_f|^2
          =\tfrac13\,\mathbb E|\nabla_i f(X)|^2.}                   \tag{3}
$$
The expectations include both draws, at fixed $I$. To prove it, let $P_i$ project onto the two-plane perpendicular to both $X_i,Y_i$. Then
$$
   \nabla_{n_i} A_f
       =\frac{r_i}{\sqrt2}\,P_i(\nabla_i f(X)+\nabla_i f(Y)).
$$
The sign between the gradients is positive. The mixed term vanishes after conditioning on $X_i,Y_i$. Indeed the conditional mean of $\nabla_i f(X)$ given $X_i$ is zero. The stabilizer of $X_i$ in the two endpoint gauges acts by every rotation on the three-dimensional tangent space, leaves the conditional law invariant and transports the gradient. The two fields remain independent given these individual link values.

Fix all of $X$. The other link $Y_i$ is uniform by gauge invariance. The scalar $t=X_i\cdot Y_i$ is symmetric, $r_i^2=(1-t)/2$, and the direction of the transverse component of $Y_i$ is uniform in the tangent sphere, independent of $t$. Hence on the tangent space at $X_i$,
$$
           \mathbb E_{Y_i}\,r_i^2 P_i
                 =\tfrac12\left(I_3-\tfrac13 I_3\right)=I_3/3 .
$$
Using both diagonal terms proves (3). The calculation allows arbitrary fixed nonnegative link speeds and polarization in two invariant functions. For a bounded nonnegative speed depending only on $t$ the right multiplier is $\frac13\mathbb E[(1-t)w(t)]$ in place of $1/3$.

## 3. An odd variational space with a restriction on the test

Use the direct integral over $S$ of the odd function spaces in (1), with energy the sum of the two-sphere gradient costs. The map $f\mapsto A_f$ is an isometry on centered invariant functions by (2). Its energy is exactly one third of the original. Thus a lower spectral bound on the **image** gives three times that bound in the original form. The image is much smaller than the full odd space. In particular, at fixed $I$ a necessary condition on a reading $A$, pulled back to pairs of configurations, is
$$
                 A(X,Y)+A(Y,Z)+A(Z,X)=0                              \tag{4}
$$
for almost every independent triple. Conversely any square-integrable antisymmetric reading satisfying (4) has the difference form, with $f(X)=\sqrt2\,\mathbb E_Y A(X,Y)$. This follows by integrating (4) in $Z$. Simultaneous gauge invariance of the reading implies invariance of this $f$ by an independent change of integration variable. Centering follows by antisymmetry.

Even quantitatively let $\mathcal P A$ be the orthogonal projection onto differences, given by this same $f$ without assuming (4). Orthogonality follows by pairing with a difference and exchanging $X,Y$ in the second term. The residual $B=A-\mathcal P A$ has zero conditional mean given either argument. The three residuals on a triple are pairwise orthogonal, since after conditioning on their common argument the other arguments are independent. Consequently
$$
      \boxed{\displaystyle
      \|A-\mathcal P A\|_2^2
          =\tfrac13\,\mathbb E|A(X,Y)+A(Y,Z)+A(Z,X)|^2 .}           \tag{5}
$$
This gives a way to separate additional slow directions created by the conditioning itself. For instance, a reading taking only the values $-1,1$ has residual squared norm at least $1/3$, as the sum of three such values is odd. If it lies in $[-1,1]$ and is within $\epsilon$ in $L^2$ of a sign, the residual norm is at least $1/\sqrt3-\epsilon$ by contraction of orthogonal projection. This bound applies to a particular reading. It does not by itself control the span of arbitrary multiples depending on $S$.

For the physical test it is enough to work with the exact image in (4). Requiring a uniform inequality for all odd functions in each conditional law fails by [the overlap argument](WILSON_EXCHANGE_OVERLAP.md). Even a uniform test on invariant differences before averaging encounters [a spatial obstruction](WILSON_ALIGNED_EXCHANGE_PLANE.md).

