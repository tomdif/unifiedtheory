# A sharp all-depth norm bound for transverse Wilson interpolation

27 December 2026 · Proof for review · [Exact alias matrix](WILSON_ISOTROPIC_ALIASES.md) · [Curvature estimates](WILSON_ISOTROPIC_CURVATURE.md) · [Localized representative](WILSON_FILTERED_LIFT.md)

## 1. The spacing factor, including all aliases

Use $J\ge1$, $N=2^J$ and the flat four-dimensional quadratic problem with the [79 directed paths](WILSON_ISOTROPIC_ALIASES.md#2-exact-matrix-calculation). Minimize
$$
   \tfrac12\|dA_0\|_2^2+
       \sum_{i=1}^J \tfrac{\alpha_i}2\|A_i-QA_{i-1}\|_2^2
$$
at prescribed $A_J$. Here $d$ is lattice curl and all the $\alpha_i$ are positive with $\alpha_i\le121/10$. This includes both [actual flat pin strengths](WILSON_FIRST_STEP_FLUX.md#1-result-and-interpretation). Use unitary Fourier transforms and the squared norm summed over links. Colors separate. Let $L_T(q)$ send the given mode $A_J(q)$ to the **transverse part** of the minimizing finest field at all its aliases. Take the full harmonic part at zero. Write $\omega(q)=4\sum_i\sin^2(q_i/2)$ and $q\in[-\pi,\pi]^4$.

**Result.** With $t=N^2\omega(q/N)$,
$$
          \boxed{\displaystyle
          \|L_T(q)\|_{\rm op}\le \frac{N}{1+t/300}
                                    \le\frac{N}{1+\omega(q)/300}.}   \tag{1}
$$
At $q=0$ the bound $N$ is attained. The assertion permits every periodic rectangular shape. It applies to the bare Wilson input followed by the indicated quadratic stack. The unconstrained operator of a chosen tree section can have large vertical components. We work modulo infinitesimal gauge transformations in this note.

## 2. The principal alias

For a one-step momentum $p$ and alias $k=p/2+\pi\ell$ use the unshifted matrix $Q(k)$ of [the alias proof (2)](WILSON_ISOTROPIC_ALIASES.md#2-exact-matrix-calculation). Its adjoint sends coarse transverse covectors to fine transverse covectors by the path identity. Use the [one-step bound (4)](WILSON_ISOTROPIC_ALIASES.md#3-a-transverse-contraction)
$$
      \sum_{k:\,2k=p}\|Q(k)^* y\|^2\le\tfrac14\|y\|^2
                                   \qquad (y\perp g(p)),              \tag{2}
$$
where $g_i(p)=e^{ip_i}-1$. All momenta are periodic.

For the principal $k=p/2$ let $x_i=\sin^2(k_i/2)$, $u=\sum x_i$, $c_i=1-x_i$. For a **unit transverse** $y$ put $a=2\|Q(k)^* y\|$. We claim for $u\le1/5$ that
$$
    1\ge a\ge 1-\tfrac{19}{15}u-\tfrac12u^2,\qquad
                      a(1-a)\le \tfrac{19}{15}u.                    \tag{3}
$$
The upper bound uses (2). Reflect to positive frequencies and use link midpoint phases. In these frames $2Q=\operatorname{diag}(\sqrt{c_i})T$ where $T$ is real symmetric, $T_{ii}=\prod_{j\ne i}c_j$, $T_{ij}=\sqrt{x_i x_j} F_{\widehat{ij}}$ and $F(x,z)=1-(x+z)/2+xz/3$ on the omitted pair. Transversality means $\sum_i d_i y_i=0$ with $d_i=\sqrt{x_i c_i}$. Hence
$$
        \sum_i x_i |y_i|^2\le \frac{u}{2(1-u)}.
$$
Indeed $\sum_i d_i^2|y_i|^2\le\tfrac12\sum_i d_i^2$ by expanding the zero square and bounding the off-diagonals by $d_i^2|y_j|^2+d_j^2|y_i|^2$ for each pair, then use $c_i\ge1-u$.

Bound $a$ from below by $\Re\langle y,2Q^* y\rangle$. Replacing $F$ by one costs at most $u^2/2$, since $|F-1|\le u/2$ and $\sum_i\sqrt{x_i}|y_i|\le\sqrt u$. Transversality then makes the off-diagonal part equal to $-\sum_i\sqrt{c_i}x_i|y_i|^2$. Since $\prod_{j\ne i} c_j\ge1-u+x_i$, we get
$$
 \begin{aligned}
  a&\ge (1-u)\sum_i\sqrt{c_i}|y_i|^2-u^2/2\\
   &\ge 1-u-\frac{u}{2(1+\sqrt{1-u})}-u^2/2
                           \ \ge 1-\tfrac{19}{15}u-u^2/2 .
 \end{aligned}
$$
For the last inequality use $\sqrt{1-u}\ge7/8$. Put $z=19u/15+u^2/2<1/2$. Then $a(1-a)\le z(1-z)\le19u/15$. This proves (3).

## 3. Charging the attenuation to the pin variances

Suppose $q\ne0$. For a unit transverse covector $y$ at $q$, let $Y_i$ be the list of covectors after $i$ full adjoint steps, at **all** $2^{4i}$ aliases, with $Y_0=y$. Equation (2) gives $\|Y_i\|^2\le4^{-i}$. Write
$$
 \begin{aligned}
  s&=\sum_{\ell}\frac{|Y_{J,\ell}|^2}{\omega(p_\ell)},\qquad
            p_\ell=(q+2\pi\ell)/N,\\
  \nu&=\sum_{i=0}^{J-1}\frac{\|Y_i\|^2}{\alpha_{J-i}},
         \qquad z=\sqrt{t s}.
 \end{aligned}
$$
Every alias has $\omega(p_\ell)\ge \omega(q/N)$, so $0\le z\le1$. In these variables the key estimate is
$$
                         t\nu-z(1-z)\ge t/300.                       \tag{4}
$$
For $t\ge16/5$, just use $\nu\ge10/121$ and $z(1-z)\le1/4$.

For $0<t\le16/5$ follow the single principal alias through all steps. At step $i$ with $1\le i\le J$ use (3) on the normalized previous principal covector and call the factor $a_i$. Put $u_i=\omega(q/2^i)/4$. By the double-angle inequality,
$$
            16\cdot4^{i-1}u_i=4^i\omega(q/2^i)\le t,
             \qquad \sum_i u_i\le t/12\le4/15 .
$$
Thus each $u_i\le1/5$, all $a_i>0$, and
$$
  A_i=\prod_{j=1}^i a_j=2^i |Y_{i,0}|,\qquad
  A_0=1,\qquad
  A_J\ge 1-\left(\tfrac{19}{15}+\tfrac1{10}\right)\tfrac4{15}>1/2 .
$$
The principal term in $s$ alone gives $z\ge A_J$. Monotonicity on $[1/2,1]$ and the bound $A_J\le A_{i-1}a_i$ now imply
$$
 \begin{aligned}
       z(1-z)&\le A_J(1-A_J)
         =\sum_{i=1}^J A_J A_{i-1}(1-a_i)\\
         &\le\sum_{i=1}^J A_{i-1}^2 a_i(1-a_i)
         \le \frac{19t}{240}\sum_{i=1}^J 4^{1-i}A_{i-1}^2,\\
       t\nu&\ge\frac{10t}{121}\sum_{i=1}^J 4^{1-i}A_{i-1}^2 .
 \end{aligned}
$$
The difference of coefficients exceeds $1/300$, and the first term of the common sum is one. This proves (4). The lower bound on the pin contribution uses only the principal path. The upper bound on $z$ and the next calculation retain **all** paths.

## 4. From covectors to the minimizing field

Let $D_J$ be the transverse compliance, the inverse effective precision on the final transverse space. By the quadratic dual calculation [of the alias proof (3)](WILSON_ISOTROPIC_ALIASES.md#2-exact-matrix-calculation), $y^*D_J y=s+\nu$. More explicitly, use the finest field and independent pin errors as linear variables. The final transverse constraint is the sum of their forward projections, with a longitudinal discrepancy at nonzero $q$ removable by a pure gauge at zero cost. For final value $D_J y$ the minimizing transverse finest field has entries $Y_{J,\ell}/\omega(p_\ell)$, and the corresponding pin errors are $Y_i/\alpha_{J-i}$. These are the inverse-cost matrices applied to the adjoints of the constraint. Their projected value is exactly $D_J y$ and the cross term against a variation with zero projected value is zero.

The finest squared norm is at most $s/\omega(q/N)=N^2 z^2/t^2$. The final norm is at least $s+\nu=(z^2+t\nu)/t$ by Cauchy. By (4), $z^2+t\nu\ge z+t/300\ge z(1+t/300)$. This proves (1) for these final values. Scaling and invertibility of $D_J$ give every transverse input. A longitudinal input is obtained by propagating an exact gradient, with zero transverse finest part. At zero frequency the constant final field is realized by a constant finest field of amplitude $1/N$ per link in position space, at zero cost. Its norm factor is $N$ because there are $N^4$ fine sites per final cell. Any other zero-cost field differs by gauge and cannot change this harmonic part. Finally $t\ge\omega(q)$ by the same double-angle inequality.

The result is sharp at the harmonic mode. In particular a strict improvement in the overall norm at every depth would require additional restrictions. The strict gain in (1) is a frequency-dependent one.
