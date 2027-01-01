# Partial generators and the precision matrix of the time rows

29 December 2026 · Analytic proof for review · [Cylinder application](WILSON_CYLINDER_RANKS.md) · [Earlier scalar comparison](WILSON_SCALAR_FLOW.md)

## 1. An exact residual identity

Take a smooth strictly positive law on a finite product of compact connected Riemannian manifolds without boundary. Write its density as proportional to $e^{-V}$, and give factor $i$ speed $c_i>0$ and a real position $a_i$. Use weighted adjoints, $L_i=c_i d_i^*d_i$ on scalar functions, $L=\sum_i L_i$. All projections below are in the actual scalar probability space. Use real functions, or take the real parts of the indicated complex pairings.

Let $\mathcal H$ be a finite-dimensional space of centered smooth functions, $\Pi$ its orthogonal projector. Take $F\in\mathcal H$, $w=L^{-1}F$ on the centered space, and put
$$
     v_i=\Pi L_i w,\qquad r_i=(1-\Pi)L_i w,\qquad
     A(z)=-\sum_{i<j}(a_i-a_j)^2\operatorname{Re}\langle z_i,z_j\rangle .
$$
Then
$$
 \boxed{\displaystyle
   A(v)+\left\|\sum_i a_i r_i\right\|^2=A((L_i w)_i)
      \le \sum_{i<j}(a_i-a_j)^2\sqrt{c_i c_j}\,
                  m_{ij}\sqrt{E_i E_j},}                           \tag{1}
$$
where $m_{ij}$ bounds the pointwise operator norm of the mixed Hessian $(\nabla^2 V)_{ij}$ and $E_i=c_i\|d_i w\|^2$. Existence and smoothness of $w$ follow from compact ellipticity and connectedness. This argument never divides by a spectral gap on differential forms.

Indeed $\sum_i r_i=0$ because $Lw=F$. Expanding the squared differences in $A(r)$ gives $\|\sum_i a_i r_i\|^2$, and projection splits every pairing. For distinct factors the two integrations by parts give
$$
 \operatorname{Re}\langle L_i w,L_j w\rangle
    =c_ic_j\big(\|d_i d_j w\|^2+
      \operatorname{Re}\langle d_i w,(\nabla^2 V)_{ij}d_j w\rangle\big).
$$
The derivatives commute across different factors, and differentiating the drift $d_j V$ supplies exactly the mixed Hessian. Drop the nonnegative mixed derivative square in the lower bound on this pairing. This proves (1), including cases with arbitrarily large unmixed curvature.

## 2. A Wilson path with free time endpoints in stationarity

Fix a finite spatial Wilson torus, including a translated spatial identification as in [the shifted cut](WILSON_SHIFTED_FOLD_SECTOR.md). Require local plaquettes with four distinct links and the usual incidences. Take the stationary law on $N\ge2$ consecutive spatial cuts $X_0,\dots,X_{N-1}$ and all intervening temporal links, with the ordinary isotropic Wilson coefficient $b>0$. At the two ends retain the positive transfer ground factors and the corresponding half spatial weights. Thus the cut marginal process on gauge-invariant functions is exactly stationary. These endpoint factors may have arbitrarily long spatial dependence within an endpoint.

Assign the integer position $j$ to spatial links of $X_j$, and $j+1/2$ to the joining time links. Give the two types speeds $1$ and $c>0$ respectively. For the unit round metric each mixed plaquette block costs at most $b$, by quaternion multiplication with unit factors and taking the real part. Bounds for pairs with several incidences may sum the costs. Every term in $V$ restricted to a single cut, including the Perron factors, has zero distance in (1).

Let $E_s$ and $E_t$ sum $E_i$ on spatial and temporal links. In (1) the pairs of successive spatial copies cost at most $b E_s$ by $2xy\le x^2+y^2$. Mixed temporal and spatial pairs have squared distance $1/4$. Each spatial link has at most four such incidences, each temporal link twelve. The two temporal edges of one plaquette have equal position. Hence
$$
 A(v)\le b[E_s+\sqrt{3c}\sqrt{E_s E_t}]
       \le \frac{J}{2}\langle F,L^{-1}F\rangle,\qquad
                   J=b(1+\sqrt{1+3c}).                            \tag{2}
$$
The last inequality is the top eigenvalue of the two by two quadratic form, with $E_s+E_t=\langle F,L^{-1}F\rangle$.

For **temporal gauge on the interval**, set the time links to the identity, keep the full spatial variables at all times and quotient by no local constraints in the elliptic problem. The law with the same endpoint factors is smooth positive and now has just the product kinetic weight between neighbors. All gauge-invariant cut correlations agree by a vertex gauge change integrated against Haar. Use $J=2b$ in this version, which has only spatial derivatives. Its scalar generator is different from the one at $c=1$ on the gauge-invariant space with time links present.

## 3. Computing the projected pairings

Let $f_\ell$ be a finite orthonormal family of nonconstant physical transfer eigenfunctions in the stationary cut law, with Perron-normalized eigenvalues $0<r_\ell<1$. Write $f_{\ell j}=f_\ell(X_j)$, take $\mathcal H$ their span, and use the convention conjugate-linear in the first variable. Stationarity gives
$$
     \langle f_{\ell i}, f_{h j}\rangle
                  =\mathbf1_{\ell=h}\,(R_\ell)_{ij},\qquad
             (R_\ell)_{ij}=r_\ell^{|i-j|}.
$$
The inverse of each block is
$$
  R_\ell^{-1}=\frac1{1-r_\ell^2}
     \begin{pmatrix}
         1&-r_\ell&&\\
         -r_\ell&1+r_\ell^2&-r_\ell&\\
            &\ddots&\ddots&\ddots\\
            &&-r_\ell&1
     \end{pmatrix} .                                               \tag{3}
$$
For $N=2$ there are only the endpoint diagonals. Multiplication gives the identity by the geometric progression on both sides of each column.

Choose $u_\ell\in\mathbb C^N$ freely and set
$$
       F=\sum_{\ell,j}(R_\ell^{-1}u_\ell)_j f_{\ell j}.
$$
Thus $\langle f_{\ell j},F\rangle=u_{\ell j}$. Every temporal link has $v_i=0$ by integration by parts since the rows ignore it. For $V_j=\sum_{i\in X_j} v_i$, testing against any $f_{\ell h}$ gives zero when $h\ne j$ for the same reason. At $h=j$ this pairing is $u_{\ell j}$ since the partial generators sum to $L$. Hence $V_j$ is the combination of the dual rows at $j$ with coefficients $u_{\ell j}$. The dual Gram matrix is (3). Combining (1)–(3) yields
$$
 \boxed{\displaystyle
 \sum_\ell\frac{2 r_\ell}{1-r_\ell^2}
                 \sum_{j=0}^{N-2}\operatorname{Re}
                        (\bar u_{\ell j}u_{\ell,j+1})
       \le J\langle F,L^{-1}F\rangle,\qquad
 \|F\|^2=\sum_\ell u_\ell^*R_\ell^{-1}u_\ell .}                    \tag{4}
$$
No estimate on spatial derivatives of a transfer eigenvector was used. Arbitrarily many different transfer eigenvalues are allowed in this single inverse quadratic-form inequality.

