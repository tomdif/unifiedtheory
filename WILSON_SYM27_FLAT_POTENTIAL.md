# Recovering the fine Wilson winding potential on the terminal cylinder

23 December 2026 · Research proof for review · [Fixed-side cylinder](WILSON_SYM27_FIXED_CYLINDER.md) · [Winding recursion](WILSON_SYM27_CYLINDER.md) · [Bare potential](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/bare/README.md)

## 1. Statement

Use the analytic hypotheses of the cylinder calculation, including the uniform stationary estimates and the compact real measure estimates. Fix a sufficiently large terminal spatial period $m$ and let $b=b_k\to\infty$ with any allowed number $k$ of prior doubling steps from $B=b_0$. The fine size is $n=2^k m$, and the intermediate sizes are $m_i=2^{k-i}m$. All errors here tending to zero with $b$ are uniform in $k$ for that fixed $m$.

For a triple $\alpha\in\mathbb R^3$ take the static flat field $Z_i(\alpha)$ with spatial links $\exp(e\alpha_\mu/m_i)$ along any one unit imaginary axis $e$, and temporal links one. On the cylinder define $H_i(\alpha)$ to be the sum over one spatial slice of the density $h_i$ of (6) of the winding recursion at this field. It is defined from the switch level $j$ onwards and $H_j=0$. The other smooth additions $D_i,f_i$ on flat lifts are independent of $\alpha$ because they are gauge invariant on the cover. Indeed the field lifts to a pure gauge there. The action $A_i$ vanishes.

The temporal gauge quadratic integral in the remaining spatial links has a log determinant per time step denoted by $F_i(\alpha)$ and computed below. For a function $J$ write $\Delta J(\alpha)=J(\alpha)-J(0)$. We will prove
$$
 \boxed{\displaystyle
   \Delta F_k(\alpha)+\Delta H_k(\alpha)
           =\frac{V_n(\alpha)}{m}+o_b(1),\quad
 V_n(\alpha)=2n\!\sum_{p\in(2\pi/n)(\mathbb Z/n)^3}
      [h(p+2\alpha/n)-h(p)],\quad
 h(p)=2\operatorname{arsinh}\sqrt{\sum_{\mu=1}^3\sin^2(p_\mu/2)} .} \tag{1}
$$
The function $h(p)$ is the spatial dispersion and distinct from the densities $h_i$. We need the error in (1) **per unit time**, for comparisons over transition intervals. Its product by an exponentially large time length need not be small. The cylinder reduction already keeps $h_k$ throughout the long ring.

## 2. Temporal gauge determinants

At level $i$, let $M_i(q)$ be the positive metric on two-forms of [the flat quadratic extension](WILSON_SYM27_POSITIVE.md#2-a-uniformly-positive-extension-from-exact-two-forms), including the symmetry average, with $M_0=I$. Write $M_{i,\perp}$ for its compression to the image of the curl at $q\ne0$ and $g_i(q)=-\tfrac12\log\det M_{i,\perp}(q)$, continuously set to zero at $q=0$. The symbol of the Hessian is $d_1^*M_i d_1$, since the remaining classical terms have at least three insertions. The compression is uniformly positive, and $g_i$ has a uniform Lipschitz bound by [§3.2 of the trace argument](WILSON_SYM27_REFINED_TRACE.md#32-the-smooth-compression). Left-trivialized tangent links around the flat field see the same symbol at spatial momentum $p+2a\alpha/m_i$, for the three adjoint weights $a=0,\pm1$, by trivializing that field on the cover. The colors in the complexified determinant have their full multiplicities.

For time momentum $\theta\ne0$ modulo $2\pi$, put $q=(p+2a\alpha/m_i,\theta)$ and restrict the curl $d_1(q)$ to the three spatial links by setting the time tangent to zero. Call this map $D(q)$. Then
$$
 \det[D(q)^*M_i(q)D(q)]
     =4\sin^2(\theta/2)\,\lambda(q)^2\det M_{i,\perp}(q),
       \qquad \lambda(q)=4\sum_{\mu=1}^4\sin^2(q_\mu/2).              \tag{2}
$$
Indeed the columns of $D$ span the curl image since the gradient has nonzero time component. With identity metric the Gram matrix is $\lambda I_3$ minus the outer product of the spatial gradient with itself, with eigenvalues $\lambda,\lambda,4\sin^2(\theta/2)$. Inserting the metric multiplies its determinant by the indicated compression.

Use antiperiodic time for the **real tangent variables** over an even or odd number $r$ of times, keeping the original flat background. Its frequencies are $(2l+1)\pi/r$, $0\le l<r$. There is no zero. The product of the temporal eigenvalues in (2) is 4. For each shifted spatial momentum $z$ the product of $\lambda$ over these times is
$e^{r h(z)}(1+e^{-r h(z)})^2$.
Consequently half the log determinant per tick tends to
$$
 F_i(\alpha)=\sum_{p,a}
         \left[h(p+2a\alpha/m_i)
              -\int_{-\pi}^{\pi}g_i(p+2a\alpha/m_i,\theta)
                                                \frac{d\theta}{2\pi}\right]. \tag{3}
$$
The discrepancy for $r$ time points is at most $C m_i^3/r$ **per tick**, by the product and the Lipschitz bound. In particular $2^k\Delta F_0=V_n/m$. Formula (2) also controls determinants on long intervals with endpoint conditions by a boundary comparison. The antiperiod is only a calculation device for (2)–(3).

## 3. Cancellation for one integration

Let $P_i(\alpha)$ be half the log determinant per **output** time step of the positive high Hessian with output fixed, in the cell-tree coordinates at the flat pullback of $Z_{i+1}(\alpha)$. The determinant means the sum of the diagonal logs over one output spatial slice on the infinite cylinder, with all its internal vector indices. Equivalently it is the limit with antiperiodic time for the high variables. Uniform positivity and the exponential row norms give this identification, for instance by a uniformly convergent series for $\log$ after division by a fixed larger scalar. Fixed powers converge by the exponential tails. Then
$$
                     \Delta P_i=2\Delta F_i-\Delta F_{i+1}.            \tag{4}
$$

To see this without gauge zero modes use a finite time of $r$ output cells and $2r$ input slices, antiperiodic for all tangents and infinitesimal gauges. Choose the input background as the flat cell pullback, with spatial holonomies the same as those of the output and temporal links one. It is gauge equivalent by a time-independent transformation to the constant representative. The joint quadratic cost is the input Hessian form with factor $1/2$ plus the normalized pin cost
$\alpha_{\rm pin}\|\mathcal L X-Y\|^2/2$, where $\mathcal L$ is the block differential, $X$ the input and $Y$ the output tangent. The pin parameter $\alpha_{\rm pin}\ge4$ is fixed and distinct from the angles. The differential intertwines gauge columns at the retained vertices. This holds on the antiperiodic variables by ordinary differentiation on the cover and restriction to that subspace. Equivalently use twice the time length and the odd eigenspace for translation by half a period. All Hessians on the odd subspace, including the Schur complement, are restrictions of the full real Hessians.

Integrate the joint Gaussian modulo the simultaneous infinitesimal input gauges, with the same Euclidean gauge coordinates in both evaluations. More explicitly, parameterize all variables by a linear slice and the image of the full gauge parameter. The absolute Jacobian is the determinant of the gauge columns on the eliminated raw coordinates. Changing slices induces a linear bijection on the retained coordinates, with this Jacobian ratio, since the transformation on the gauge parameter has identity diagonal block. The action is independent of that parameter.

1. Eliminate all temporal input links and keep every output variable. The eliminated-coordinate gauge determinant is the determinant of the temporal difference on antiperiodic gauges, independent of the spatial holonomy. The integral in $Y$ is just a translated Gaussian with fixed Hessian. The angle-dependent negative log integral is therefore that of the input temporal-gauge determinant.
2. Eliminate the within-cell input trees and the temporal **output** links. Order the gauge coordinates by the values at retained roots followed by the other sites in tree order. The output temporal rows involve only the root gauges, with the same temporal difference at output size. The derivative at the child vertex of a tree link is an orthogonal Lie algebra transport, giving absolute determinant one for each remaining diagonal block. Thus the gauge determinant is again independent of the angles. First integrate all free input variables. This gives the high determinant with output fixed. The remaining Hessian is the temporal restriction of the output Hessian by stationary elimination. The cell coordinates of this elimination have Euclidean tangent density at zero.

Both choices are invertible on the indicated gauge columns and all Gaussian integrals are finite. Subtract the same calculation at angle zero, divide by $r$ and pass to the limit. The input has twice as many time steps. This proves (4), including the factor two. Normalizing the pin as a probability in its output contributes no angle dependence.

One further property is
$$
                      |\Delta P_i|\le C m_{i+1}^3 e^{-c m_{i+1}} .    \tag{5}
$$
Trivialize the spatial connection on the cover. The high Hessian there is gauge conjugate to the one at the identity, by the equivariance of the cell tree and pin. The tree-root rotation acts within the fixed finite family of high coordinates per cell. Its diagonal log trace is unchanged. Comparing the spatial periodization with the distinct cover variables costs $C e^{-c m_{i+1}}$ per cell. To justify this directly, both Hessians have a uniform positive lower bound and uniform exponential rows. Write $\log H$ as the integral of $(H-I)(I+v(H-I))^{-1}$ for $0\le v\le1$. The inverses have uniform exponential rows at a smaller rate by conjugation with a distance weight. On a periodic lifted background the periodized inverse is the inverse of the periodization, by absolute convergence and multiplying the two matrices. The same holds for the log. Only images at a nonzero spatial multiple of the period can change the diagonal trace. This proves (5).

## 4. The actual correction on the cylinder

The leading Gaussian part of the normalized negative log in (4) of the winding recursion is exactly the high determinant just used. The error in the **flat** recursion is
$$
 \Delta H_{i+1}= \Delta P_i + 2\Delta H_i+\varepsilon_i,\qquad
            |\varepsilon_i|\le C m_{i+1}^3 b_i^{-1/2}
                    \quad(j\le i<k).                                \tag{6}
$$
Here are details of the bound.

* In the anchored Gaussian interpolation use the covariance identity (4) in [the compact calculation](WILSON_SYM27_COMPACT_REFERENCE.md#3-the-compact-regular-recursion). The radial barrier gradient error is exponentially small per base. The principal term is the diagonal log by the identical inverse formula as in §3. The initial compact Gaussian constants have no angle dependence. For the remaining high-reference interpolation the centered classical remainder costs $O(b_i^{-1/2})$ per base by the third Taylor term and fixed moments. The lower-order interaction difference and Haar term obey the same bound. The $f_i$ tilt in that calculation has magnitude $O_P(b_i^{1-P})$ per base. These estimates use the compact pivot and link moment bounds, with periodic spatial distances. The cover expression being subtracted in the definition of $r_i^{\rm sp}$ has no angular variation.
* For the additional tilt of $h_i$ in (6) of the winding recursion replace the observable in its normalized expectation by its value at the stationary pullback. Integrate along the segment in the compact balls, using the strong first derivative sum and the fixed first moments in the tilted law. This costs $O(b_i^{-1/2})$ per input offset, uniformly in the tilt parameter. At flat output the pullback is flat and has exactly the same three holonomies. Its gauge-equivalent constant representative gives the same value. Summing the 16 offsets over the output spatial slice counts two input spatial slices, giving $2\Delta H_i$.

We use (6) only where its error is advantageous. By the fixed cylinder estimate and (5) one also has
$$
          |\varepsilon_i|\le C m_{i+1}^3 e^{-c m_{i+1}}               \tag{7}
$$
by bounding all terms of the equality separately. For $i<j$ temporarily define $H_i=0$, $\varepsilon_i=-\Delta P_i$ so (7) and the equality still apply. When $j>0$, $m_j\ge C_* b_j$ at the switch, so for each fixed number of steps back from $k$ the estimate (6) eventually applies whenever the step exists. If $j=0$ it already applies everywhere.

Substitution of (4) into (6) gives
$$
  \Delta F_k+\Delta H_k =
             2^k\Delta F_0+\sum_{i<k}2^{k-1-i}\varepsilon_i .
$$
For $m_{i+1}=2^l m$ the summands are bounded by $C 2^l(2^lm)^3 e^{-c2^l m}$, summable uniformly in the depth. On every fixed finite initial range in $l$ the errors tend to zero uniformly by (6), the compensated running bound and $b_i\ge b-O(1)$. This proves (1). Taking the absolute bound on $H_k$ instead would leave an uncontrolled fixed error for the exponential rate at fixed $m$.

## 5. Uniform potential facts

Write $v_n(x)=V_n(x,0,0)$ and
$$
                      S_n=\int_0^\pi\sqrt{2v_n(x)}\,dx .
$$
By [the Fourier calculation for the bare potential](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/bare/integral.md), §3 and the lower bound (9) in [the trace argument](WILSON_SYM27_REFINED_TRACE.md#33-the-scalar-part-at-growing-aspect), uniformly for $n\ge m$ sufficiently large,
$$
 \begin{gathered}
   V_n(\alpha)\ge v_n(\alpha_i)\ge0,\quad
        c\,\mathrm{dist}(\alpha,\pi\mathbb Z^3)
               \le V_n(\alpha)\le C\,\mathrm{dist}(\alpha,\pi\mathbb Z^3),\\
   V_n(\alpha)=\frac2{\pi^2}
        \sum_{j\in\mathbb Z^3\setminus\{0\}}
           \frac{1-\cos(2j\cdot\alpha)}{|j|^4}+O(n^{-2}).              \tag{8}
 \end{gathered}
$$
For the first comparison, write $h$ as a positive mixture of $1-\exp(-u\lambda_3)$ using the Gamma integrals for $1/\sqrt{s(s+4)}$ and integration in $s$. Each one-dimensional heat sum is positive and maximal at shift zero by its nonnegative Fourier coefficients. Setting the other two shifts to zero increases the product and decreases its subtraction from the unshifted product. The series estimate uses the $|p|$ singularity as in the trace proof. The functions are invariant under each sign change and addition of any $\pi\mathbb Z^3$ vector. They have a common modulus of continuity by the summable Fourier bounds. In particular $S_n$ have uniform positive lower and finite upper bounds and converge to the integral of the square root of twice the limiting one-direction potential.

