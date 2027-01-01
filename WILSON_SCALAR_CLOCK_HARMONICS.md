# Angular modes of the fixed-mass plane correlation

29 December 2026 · Proof for review · [Plane functions](WILSON_SCALAR_CLOCK_SLICES.md) · [Polynomials and scalar rigidity](WILSON_SCALAR_CLOCK_RIGIDITY.md)

## 1. Growth and angular coefficients

Assume [the hypotheses on shrinking symmetric marks](WILSON_SCALAR_CLOCK_SLICES.md#1-a-point-limit-with-lattice-symmetries). In this section it is enough that along the chosen limit
$$
            C(t,0,0)=O(t^{-10})\qquad(t\downarrow0).                \tag{1}
$$
The final scalar result will use the strict little-oh version. For each of the three axes, the conditional functions $F$ of [equation (3)](WILSON_SCALAR_CLOCK_SLICES.md#3-conditional-plane-functions) obey
$$
        \sum_{j=1}^\infty 2^{-11j} F(2^{-j},0)<\infty
$$
at almost every $(m,s)$, by nonnegativity and integration using (1). Monotonicity then gives $F(t,0)=O_{m,s}(t^{-11})$. At large $t$ it is $O_{m,s}(e^{-\alpha t})$ since $\alpha>0$ and one may reserve a unit of positive time. The same holds for its first derivatives and for those of $F(t,x)$ uniformly in $x$ by reserving a little more time.

On the punctured plane put $t=r\cos\phi$, $x=r\sin\phi$. By evenness and swapping coordinates, $F$ has only cosine coefficients $a_n(r)$ of orders $n=0,4,8,\ldots$, with the constant term normalized to occur as $a_0$. Using the larger absolute coordinate for time gives an $O_{m,s}(r^{-11})$ bound at zero and exponential decay of $F$ and its radial derivative at infinity. The plane equation gives
$$
          a_n''+\frac1r a_n'-(\alpha^2+n^2/r^2)a_n=0.             \tag{2}
$$

## 2. Decay selects one solution of each radial equation

Define
$$
            K_n(z)=\int_0^\infty e^{-z\cosh u}\cosh(nu)\,du,
                                      \qquad z>0.
$$
Then $K_n(\alpha r)$ solves (2), by differentiating under the integral and twice integrating by parts in $u$. In detail, for the exponential kernel $g=e^{-z\cosh u}$ one has $(z^2\partial_z^2+z\partial_z-z^2)g=\partial_u^2 g$. The boundary terms at zero vanish by evenness, and the other end decays faster than any exponential in $u$. The function and its radial derivative decay exponentially as $r\to\infty$. The Wronskian of $a_n$ and $K_n(\alpha r)$ times $r$ is constant by (2) and zero at infinity, so $a_n(r)=c_n K_n(\alpha r)$ for a real constant $c_n$.

For integers $n>0$ the substitution $v=ze^u/2$ in the integral extended to the full line gives
$$
         z^n K_n(z)=2^{n-1}\int_0^\infty
                         v^{n-1} e^{-v-z^2/(4v)}\,dv
                            \longrightarrow 2^{n-1}(n-1)! .
$$
For $n=0$ the half-line integral gives $O(1+|\log z|)$ at small $z$ by the same substitution from $v=z/2$ upwards. Thus $c_n=0$ for $n\ge12$ by the $O(r^{-11})$ bound. Uniqueness of the Fourier coefficients at each radius gives the finite identity
$$
       F(t,x)= c_0 K_0(\alpha r)+c_4 K_4(\alpha r)\cos(4\phi)
                                 +c_8 K_8(\alpha r)\cos(8\phi).    \tag{3}
$$
If $c_8=0$, then necessarily $c_4=0$. In fact the order-four coefficient gives opposite leading signs at $\phi=0$ and $\phi=\pi/4$ as $r\downarrow0$, whereas both values of the function are nonnegative by [the filtered positivity (4)](WILSON_SCALAR_CLOCK_SLICES.md#3-conditional-plane-functions).

## 3. A degree bound along the full real line

At $x=0$, the definition of $K_n$ and (3) give
$$
 \int_{\mathbb R}e^{-t\alpha\cosh u}
       \left[H_m(\alpha\sinh u,s)
        -\frac12(c_0+c_4\cosh(4u)+c_8\cosh(8u))\right]\,du=0 .
$$
Everything inside the brackets is even by symmetry. Restrict to $u\ge0$ and use the strictly increasing variable $E=\alpha\cosh u$. Laplace uniqueness for these signed measures follows by tilting at any positive time and using polynomial approximation in $e^{-E}$. Therefore, first almost everywhere and then by continuity,
$$
              H_m(\alpha\sinh u,s)
                  =\frac12(c_0+c_4\cosh(4u)+c_8\cosh(8u)).          \tag{4}
$$
As functions of $p_i=\alpha\sinh u$, these are polynomials because
$$
     \cosh(4u)=1+8w^2+8w^4,\qquad
           \cosh(8u)=2(1+8w^2+8w^4)^2-1,\qquad w=p_i/\alpha .
$$
Thus $H_m$ on almost every such line is an even polynomial of degree at most eight. A nonzero $c_8$ forces degree exactly eight. Otherwise it is constant on that line by the last paragraph of §2. It remains to exclude the order-eight term using the **three-dimensional** short-distance bound in [the scalar rigidity proof](WILSON_SCALAR_CLOCK_RIGIDITY.md#2-why-the-order-eight-term-is-absent). A separate bound on single lines at order ten would not exclude it.

