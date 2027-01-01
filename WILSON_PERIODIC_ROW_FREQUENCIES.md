# All translation projections on an ordinary time circle

29 December 2026 · Analytic proof for review · [Path comparison](WILSON_CYLINDER_RANKS.md) · [Partial generators](WILSON_PROJECTED_ROWS.md) · [Application](WILSON_SHIFTED_CYLINDER_TEST.md)

## 1. Time frequency zero is enough for the count

Fix the bare coefficient $b>0$, mesh and finite spatial section of [the path comparison](WILSON_CYLINDER_RANKS.md#1-a-finite-comparison-with-multiplicity). This includes a spatial screw with the local Wilson incidences. On the ordinary periodic law with $m$ time steps take the scalar generator
$$
               L=\sum_i c_i d_i^* d_i,\qquad
       c_i=1\text{ on spatial links},\quad c_i=c>0\text{ on time links},
       \qquad J=b(1+\sqrt{1+3c}).
$$
In particular $J=3b$ for unit speeds. All adjoints are in the genuine periodic Gibbs law. Impose gauge invariance and any common spatial symmetry and spatial electric invariances as in the path comparison. For the scalar count also impose invariance under the time-cycle center flip. At **time frequency zero** impose time reflection as well. Remove constants once.

Use per-tick energies for the physical transfer and write $N_{\rm tr}(<g)$ for its positive-energy count strictly below $g$, in the indicated spatial and electric space. Let $N_{m,\phi}(<a)$ be the scalar count at time frequency $\phi\in2\pi\mathbb Z/m$ modulo $2\pi$, with multiplicities. Then for every $g>0$
$$
 \boxed{\displaystyle
     N_{\rm tr}(<g)\ \le\
          \liminf_{m\to\infty}N_{m,0}\big(<J(\cosh g-1)\big).}       \tag{1}
$$
More generally for $\phi_m\to\phi$ with $\cos\phi>0$,
$$
     N_{\rm tr}(<g)\ \le\
          \liminf_{m\to\infty}
             N_{m,\phi_m}\left(<J\left[\frac{\cosh g}{\cos\phi}-1\right]\right).
                                                                    \tag{2}
$$
In particular the case of time frequency zero needs **no path endpoint factors**. The time circumference tends to infinity at each fixed cutoff and fixed spatial torus. There is no assertion of a mesh-independent threshold in $m$. A sequence of unbounded circumferences is sufficient for using upper tests on the scalar side.

## 2. A finite matrix inequality

At finite $m\ge4$ use any list of real smooth gauge-invariant cut functions independent modulo constants, satisfying the imposed spatial symmetries. Center them under the actual ring law. Write $f_{hj}=f_h(X_j)$ and
$$
   B_\phi a=\frac1{\sqrt m}\sum_{h,j} a_h e^{i\phi j} f_{hj},
       \qquad C_\phi=B_\phi^*B_\phi .
$$
Use the convention in which clock translation shifts these rows forward by one. The frequency sign depends on the choice of generator and has no effect on the counts. The matrices are positive definite by full support and independence modulo constants. Distinct frequencies are orthogonal by translation invariance. For another allowed frequency $0<\theta\le\pi$ put
$$
   d=1-\cos\theta,\quad
   J_\theta=b\left(1+\sqrt{1+3c\sec^4(\theta/4)}\right),\qquad
   F=B_\phi C_\phi^{-1}u .
$$
We have
$$
 \boxed{\displaystyle
 u^*\left[\frac{C_{\phi+\theta}^{-1}+C_{\phi-\theta}^{-1}}2
                          -C_\phi^{-1}\right]u
       \le d J_\theta\langle F,L^{-1}F\rangle,\qquad
                   \|F\|^2=u^*C_\phi^{-1}u.}                       \tag{3}
$$

To see this, let $w=L^{-1}F$ centered. Use the partial generators $L_i=c_i d_i^*d_i$, with link midpoint times $a_i$ (integer for the spatial rows, half-integer for the time links). Form
$$
                        U_\pm=\sum_i e^{\pm i\theta a_i}L_i w .
$$
For any row the pairing with $U_\pm$ is its pairing with $F$ times the row phase by integration by parts. Thus $B_{\phi\pm\theta}^*U_\pm=u$, giving $\|U_\pm\|^2\ge u^*C_{\phi\pm\theta}^{-1}u$ by orthogonal projection. The averaging of the two squared norms permits complex $w$.

The excess of this average over $\|F\|^2$ is
$$
       -2\sum_{i<j}(1-\cos(\theta(a_i-a_j)))
                         \operatorname{Re}\langle L_i w,L_j w\rangle .
$$
Apply the [mixed Hessian identity](WILSON_PROJECTED_ROWS.md#1-an-exact-residual-identity). Pairs inside one time layer have zero price. A full step costs $d$, a half step costs $d\sec^2(\theta/4)/4$, also across the join since $e^{im\theta}=1$. The same incidence count as on a path bounds this excess by
$$
   2bd\left[E_s+\sqrt{3c}\sec^2(\theta/4)\sqrt{E_s E_t}\right]
          \le d J_\theta(E_s+E_t)
          = d J_\theta\langle F,L^{-1}F\rangle .
$$
This proves (3). The inverse is only on centered scalars. The sector restrictions follow because the row combinations have them and the scalar generator commutes with them. For time frequency zero each sum of the spatial rows is unchanged by time reflection. The additional electric flip acts on time links only.

## 3. The fixed-cutoff limit

Choose as rows a real orthonormal list of physical transfer eigenfunctions through a fixed positive energy cutoff, omitting the constant. Centering is still on the ring. The underlying list in the stationary cut law is fixed for this step. It is finite by compactness, and its functions are smooth and bounded at this fixed cutoff. Use a real basis of the symmetry invariants. Let $r_h=e^{-\gamma_h}\in(0,1)$ be the Perron-normalized eigenvalues.

For every sequence of grid frequencies $\xi_m\to\xi$,
$$
      C_{\xi_m}\longrightarrow\operatorname{diag}_h
           \frac{1-r_h^2}{1+r_h^2-2r_h\cos\xi}.                   \tag{4}
$$
Indeed use the positive physical transfer in Perron units on its Haar space, $T=P_0+D$ with $P_0$ the vacuum projector and $D$ of norm $\rho<1$, trace class. Smoothness on the compact finite product gives trace class, also after gauge projection. Write $D_j=T^j-P_0$ including $D_0=I-P_0$. For a separation $0\le j<m$ the periodic expectation before centering is the trace of $T^{m-j} f_h T^j f_l$ divided by $\operatorname{Tr}T^m$, with the originally centered stationary functions acting by multiplication. The term with two $P_0$ vanishes. The two terms with a single $P_0$ give $\delta_{hl}(r_h^j+r_h^{m-j})$. The term with two remainders costs $O(\rho^{m-1})$ uniformly in $j$, by the trace norm on a positive power and operator norm on the other. The normalization and subtraction of the two ring means have exponentially small cost as well. If $D=0$ the assertion for a positive list is empty. Summing the two geometric sequences at the grid phase proves (4). No spatially uniform mixing bound was used.

For the full list with $\gamma_h<g$, choose a small **fixed** $0<\theta<\pi$ and grid frequencies tending to it. Apply (3) with $\phi=\phi_m$ and the grid version of $\theta$. The limiting left-hand diagonal entry after division by $d$ is $2 r_h\cos\phi/(1-r_h^2)$. Relative to the limiting squared norm form its ratio is
$$
                       \frac{\cos\phi}{\cosh\gamma_h-\cos\phi}.
$$
Since $J_\theta\to J$ as $\theta\downarrow0$ and there is strict slack for every entry of a finite list below $g$, one can choose this fixed angle so the inverse Rayleigh quotient is strictly above the reciprocal of the threshold in (2) in the limit. The same holds uniformly on its finite-dimensional coefficient sphere at all sufficiently large $m$. Min-max gives (2), hence (1). In this argument there is no division by a vanishing frequency difference at the same time as taking the thermal limit.

## 4. A consequence when all the low time frequencies are counted

For $a>J(\cosh g-1)$ choose
$$
          0<\phi_*<\arccos\!\left(\frac{\cosh g}{1+a/J}\right).
$$
For all sufficiently large $m$, **each** grid frequency with $|\phi_m|\le\phi_*$ has at least $N_{\rm tr}(<g)$ scalar modes below $a$. A missing sequence would have a convergent subsequence contradicting (2). Thus after dropping temporal invariances, while keeping the specified spatial and electric invariances, the lower density of these scalar modes per time step is at least $\phi_* N_{\rm tr}(<g)/\pi$. Positive and negative nonzero frequencies are counted separately over the complex numbers, giving the same total dimension over the reals.

Only the exact time-zero sector is needed for (1). The fixed finite matrix inequality (3) also applies on a single circle whose thermal occupation is appreciable. It involves the inverse covariance of the chosen readings there. One cannot replace that covariance by (4) on a particular short clock.

