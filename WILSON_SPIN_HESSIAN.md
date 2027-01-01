# Exact spin and difference terms in the lattice Wilson Hessian

27 December 2026 · Proof for review · [Expansion on samples](WILSON_SPIN_EXPANSION.md) · [Calculation guide](WILSON_SPIN_CALCULATION_GUIDE.md)

## 1. Operator and constraint

In $d=4$ use the full Wilson price without the bare coefficient. In $d=3$ use just the spatial price on one time slice of the four-dimensional sample. Both conventions use
$$
               S_d(U)=\sum_{x,\ i<j}(1-\operatorname{Re}P_{ij}(x)),
\quad P_{ij}(x)=U_i(x)U_j(x+\hat i)U_i(x+\hat j)^{-1}U_j(x)^{-1}.
$$
For now the configuration is arbitrary. Let $f_i(x)$ be imaginary quaternions in the frame at the **initial** vertex. Use site sums over the periodic lattice in these directions, with optional common positive normalization in all terms including the price. Variations and forms are
$$
 \begin{aligned}
    U_i(t,x)&=\exp(t f_i(x))U_i(x),\\
    H_U(f)&=\left.\frac{d^2}{dt^2}S_d(U(t))\right|_{t=0},\\
    T_i v(x)&=\operatorname{Ad}_{U_i(x)} v(x+\hat i),\qquad D_i=I-T_i,\\
    B_U f&=\sum_i D_i^* f_i,\qquad
    H_{\tau,U}(f)=H_U(f)+\tau\|B_U f\|^2 .
 \end{aligned}
$$
$H_U$ is the intrinsic Hessian for the product of unit three-spheres, since the given curves are geodesics. The tangent to the vertex gauge transformations is the set of $(D_i v)_i$, by differentiation. Here **horizontal** means $B_U f=0$, i.e. perpendicular to all these gauge directions. On that space $H_{\tau,U}=H_U$ for every $\tau$. In particular horizontality uses the actual links and is an exact linear constraint. A penalty of one is useful for calculation.

For boxes take fields supported on the internal links and extend by zero to the periodic lattice. Evaluate the full Hessian there, including all plaquettes touching such links. All identities below continue to hold on this subspace. The divergence is tested at every vertex, including at the boundary of the box.

## 2. One face

Suppress $x,i,j$ for the moment and put
$$
 \begin{aligned}
     P&=p+F,\qquad p=\operatorname{Re}P,\quad F=\operatorname{Im}P,\\
     a&=f_i(x),\quad d'=f_j(x),\quad
        c=T_j f_i(x),\quad r=T_i f_j(x),\\
     z&=a-c=D_j f_i(x),\qquad y=d'-r=D_i f_j(x).
 \end{aligned}
$$
The prime on $d'$ distinguishes that vector from the dimension. Moving the insertions next to the first vertex gives
$$
        P(t)=e^{ta} e^{tr}P e^{-tc} e^{-td'} .
$$
Cyclically moving $P$ to the front in the real part, the list of insertions becomes $-c,-d',a,r$. For imaginary vectors $v_s$ the product of their exponentials has second derivative $-|\sum_s v_s|^2+2\sum_{s<t}v_s\times v_t$ at zero. This is the quaternion product with the ordered cross terms. Hence the exact contribution to $H_U$ is
$$
   p|z-y|^2+
      2F\cdot(2a\times d'+z\times a+d'\times y-z\times y).            \tag{1}
$$
Indeed the sum of crosses is $c\times d'-c\times a-c\times r-d'\times a-d'\times r+a\times r$.

## 3. The second spin contribution

The sum of the flat-coefficient curl squares $|z-y|^2$ plus $\|B_U f\|^2$ is
$$
       \sum_{\ell,i}\|D_\ell f_i\|^2+
          2\sum_{i<j}\langle f_i,(T_i T_j^*-T_j^* T_i)f_j\rangle .
$$
Use unitarity for the diagonal $\|D_i^* f_i\|=\|D_i f_i\|$ and subtract the mixed curl products from the mixed divergence products. Now $T_iT_j=\operatorname{Ad}_P T_jT_i$, with the face matrix acting pointwise. Consequently
$$
          T_i T_j^*-T_j^*T_i
                       = T_j^*(\operatorname{Ad}_{P^{-1}}-I)T_i .
$$
The local summand including the factor two becomes
$$
    2c\cdot(\operatorname{Ad}_{P^{-1}}-I)r
             =4p F\cdot(c\times r)
                  +4[(F\cdot c)(F\cdot r)-|F|^2 c\cdot r].            \tag{2}
$$
This follows by expanding $(p-F)r(p+F)$.

Thus the identity for the penalty-one form is
$$
 \boxed{\begin{aligned}
 H_{1,U}(f)&=\sum_{\ell,i}\|D_\ell f_i\|^2+
                           \sum_{x,\ i<j}\mathcal R_{ij}(x),\\
 \mathcal R_{ij}
   &=(p-1)|z-y|^2+
           2F\cdot(2a\times d'+z\times a+d'\times y-z\times y)\\
   &\quad+4pF\cdot((a-z)\times(d'-y))\\
   &\quad+4[(F\cdot c)(F\cdot r)-|F|^2 c\cdot r] .
 \end{aligned}}                                                       \tag{3}
$$
The full leading cross term is $8 F\cdot(a\times d')$. Retaining only (1) as a perturbation of the scalar difference energies would miss (2). Conversely discarding every term with a difference of $f$ would lose contributions at the same order after minimization over short wavelengths. These corrections matter even on a sequence of samples with maximum face error tending to zero.
