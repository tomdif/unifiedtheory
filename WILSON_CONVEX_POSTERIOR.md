# A uniformly convex extension in moving coordinates

27 December 2026 · Proof for review · [Full-group comparison](WILSON_PROTECTED_STACK.md) · [Velocity field](WILSON_LOCAL_TRANSPORT_FIELD.md) · [Return to the compact links](WILSON_POSTERIOR_CONTINUITY.md)

## 1. Purpose and notation

Use the actual four-dimensional periodic $SU(2)$ Wilson law with the normalized scale-two observation [stack](WILSON_PINNED_ENERGY.md#1-model-and-conclusion), $J\ge1$, $N=2^J$. In the simultaneous tree section retain $D=(V,U_F)$ and integrate over the remaining free links $I$. Use $L^\circ,H^\circ$ for the [smooth comparison](WILSON_PROTECTED_STACK.md#1-data-and-comparison), and $Z(D)=U_*^\circ(D)$ for its classical center. The true negative log in these compact variables is $L=\sum_h L_h$ with the same data-independent constants omitted. We will construct an auxiliary potential on Euclidean space for every $D$. It will be used for a differential identity on the **original** probability measure. It is never necessary that the true full configuration lie in a single chart with high probability.

Write $x_i$ for the real coordinates of vectors $x_e\in\mathbb R^3$ and
$$
    U_e=\exp(x_e)Z_e(D),\qquad
    J_e(x_e)=\left(\frac{\sin |x_e|}{|x_e|}\right)^2 .
$$
The data derivative $\partial_v$ in this note is taken **at fixed $x$**, where $v$ is a unit tangent direction at any one data link. Unless otherwise indicated, $P$ denotes a polynomial $C N^a$, free of the periods, of the retained list and of the data. Use $b\ge P$. The bounds hold at any fixed, finite list of orders on increasing $P$. All diameters use final cells and periodic maximum distance.

## 2. Construction

On a small product chart about zero take
$$
     \Phi^{\mathrm{loc}}(x,D)
          = b^{-1}\left(L^\circ(\exp(x)Z,D)-\sum_{e\in I}\log J_e(x_e)\right).
$$
Sum its local terms using their original indexing (including one term per Haar Jacobian and splitting the anchors per link). Each term $\phi_a$ has a stencil $I_a$ of bounded size in the **variable $x$**, near its cell $a$. If a price reads repeated links, flatten repeated arguments by the ordinary chain rule. Its dependence on the center, hence on $D$, need not be strictly local.

At $x=0$, the Hessian is between $P^{-1}I$ and $PI$. This follows from the comparison classical Hessian and the uniform local derivative bounds on the logarithmic normalizers and Haar factor in [the comparison expansion](WILSON_PROTECTED_ACTION.md#2-marked-expansions). For each term, derivatives of any fixed order with respect to $x$ are bounded by $P$ on a small inverse-polynomial stencil chart. Their derivatives with respect to one data link $v$ are bounded by $P e^{-d(a,v)/P}$, since the dependence is explicit on a fixed neighborhood and through $Z$ whose data derivatives decay exponentially. The same estimates hold for the undifferentiated terms. The term $\phi_a$ may include a constant price at a failed test. The product of the cutoff with the combined pin term has the stated bounds by the active mean property.

Write $T_2\phi_a$ for the Taylor polynomial through degree two in the stencil at zero. Choose a smooth radial bump $\theta_a(x)$ equal to one on $|x_{I_a}|\le r$ and zero on $|x_{I_a}|\ge2r$ with fixed profile, taking $r$ an inverse polynomial. Define on all of $\mathbb R^{3|I|}$
$$
   \Phi=\sum_a\left(T_2\phi_a+\theta_a(\phi_a-T_2\phi_a)\right),
               \qquad h_v=\partial_v\Phi .                            \tag{1}
$$
Outside the bump support no evaluation of $\phi_a$ is needed. Each added Taylor remainder has second derivatives bounded by $P r$ by the product rule, including derivatives of the bump. Since a coordinate meets at most $P$ terms, choose $r$ sufficiently small for the sum of such absolute Hessian entries in any row to be at most half the lower bound at zero. After renaming polynomials we obtain on all of Euclidean space
$$
          P^{-1} I\le \nabla^2\Phi(x)\le P I.                         \tag{2}
$$
The extension agrees term by term with the chart formula on the inner stencil balls, including derivatives. For each order $\ge2$ its coordinate derivatives have fixed range, polynomial row sums, and for $h_v$ the same bounds with the exponential in the distance to $v$. First derivatives of terms grow at most linearly in the stencil variables. The terms themselves grow at most quadratically. In particular
$$
 |\partial_i h_v(x)|\le P e^{-d(i,v)/P}
                         \left(b^{-1}+\sum_{j:\ d(i,j)\le R}|x_j|\right)
                                                                        \tag{3}
$$
for an absolute $R$. Indeed $\nabla_x H^\circ(\exp(x)Z,D)|_{x=0}=0$ for every $D$, so that the derivative of this **sum** in $v$ is also zero. All remaining contributions to the gradient at the origin contain $b^{-1}$ with bounded differentiated factors. Also $\|\nabla\Phi(0)\|_\infty\le P/b$.

## 3. Where the extension differs in a true sample

For each cell set $A$ and the original law on $(D,U)$ there is a polynomial with
$$
    \mathbb E\exp\!\left(\frac{b}{P}
               \sum_{e\in I,\ x(e)\in A}|U_e-Z_e|^2\right)
                    \le e^{|A|}.                                     \tag{4}
$$
Here $x(e)$ in the subscript denotes a final cell. To check (4), first the [stack energy argument](WILSON_STACK_ENERGY_MOMENTS.md#1-keeping-the-spatial-sum-in-the-moment-inequality) bounds scaled final face chords and the deviations of all lower links from $\bar U$ by a nonnegative deterministic matrix applied to the square roots of the primitive scaled prices. Absolute row and column sums are polynomial.

For the shift from $\bar U_I$ to $Z$ use the free log chart at $\bar U_I$. At the origin the gradient of $H^\circ$ is bounded componentwise by a polynomial times a local sum of final face chords and deviations of retained links from the lift. Indeed the anchors have zero gradient, and the active prices use the local frame estimate with the actual local deviations. The matrix averaged along the segment from the origin to the stationary point in these coordinates, of Hessians of $H^\circ$, has fixed range and spectrum in $[1/P,P]$ by the small chart estimates of [the comparison proof](WILSON_PROTECTED_STACK.md#2-coercivity-and-a-smooth-center). Its inverse has the deterministic absolute envelope $P e^{-d/P}$ by its geometric series. The stationary equation thus gives a nonnegative deterministic matrix bound on the shift of the same row and column type. Composing and using the argument for [the simultaneous moment (3)](WILSON_STACK_ENERGY_MOMENTS.md#3-one-exponential-inequality-including-the-transformed-variables) gives (4). No scalar shift of size $\eta$ is left in this estimate.

Choose an inverse polynomial $\delta$ so small that, if $|U_e-Z_e|<2\delta$ at every link of a stencil, all its principal left logs are in the inner Taylor ball of §2. A fixed-radius neighborhood of a given cell has probability at most $e^{-b/P}$ of either of the following violations after increasing $P$.

* A cell is in the [data exception list](WILSON_PROTECTED_STACK.md#1-data-and-comparison).
* An integrated link satisfies $|U_e-Z_e|\ge\delta$.

This follows from (4), the data estimate and a union bound. These are marginal statements at a specified location. The [compact link argument](WILSON_POSTERIOR_CONTINUITY.md) will retain the individual violations, since a global union bound would not be uniform over periods.
