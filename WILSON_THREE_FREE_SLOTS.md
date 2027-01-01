# Bounding longer determinant cycles while retaining three freely chosen fields

29 December 2026 · Proof for review · [Initial expansion](WILSON_SHORT_GHOST_CYCLES.md) · [Flow orders](WILSON_HIGHER_FLOW_ORDERS.md)

## 1. Two input classes

Fix an arbitrary finite expansion order $N\ge4$ and use [the finite polynomial equations](WILSON_RUNNING_POLYNOMIALS.md) through order $N$, meaning modulo $g^{N+1}$, with the determinant series in (1) of [the local expansion](WILSON_SHORT_GHOST_CYCLES.md#1-statement) continued to cycle length $N$. All operations defining the coefficients and all support inductions apply to this fixed order. Write $H_*=2^T\le C B^2$ for the maximum scale, $r=2^s$ for the scale at time $s\le T$ and $\ell=\log(2B)$. Constants and all fixed multiples in the spatial margins may depend on $N$.

Let $\mathcal B_r$ consist of fields $x$ with $|\partial^j x|\le r^{-1-j}$ for $j=0,1,2$, over the required domain, in bounded component norms. Define
$$
       \mathcal B_r^*=\{x\in\mathcal B_r:\ x=d^*\Psi,\
                                              |\Psi|\le1\}.
$$
The representation uses the link cancellation of an adjoint curl. For a homogeneous polynomial $p$ of degree $k$ use its symmetric multilinear form $p^{[k]}$, with $p^{[k]}(x,\ldots,x)=p(x)$. Let $N_r^*(p)$ bound the output on tuples in which **up to three** slots are arbitrary in $\mathcal B_r$ and all others are in $\mathcal B_r^*$. Use the supremum over such tuples and over any output site. For a polynomial of several degrees use the sum of these bounds. For $1\le u\le r$ the homogeneous quantities obey
$$
              N_r^*(p)\le (u/r)^{\min(k,3)} N_u^*(p).               \tag{1}
$$
Indeed declare $\min(k,3)$ slots free, including every slot that lacks a primitive. Those inputs belong to $(u/r)\mathcal B_u$. Every other input belongs to $\mathcal B_u^*$ with its original primitive. Rescaling all the primitives by $r/u$ would not preserve their required bound.

For precision one can use local norms at each stage. For a bare force row or mark allow input arrays on a ball containing its stencils with a two-cell collar. For a derivative or product allow a ball containing every argument ball used to evaluate the right side, including the covariance ranges with collars. Integrals use the supremum of the required radii. This recursion has bounded depth at any fixed order by increasing order and decreasing degree in (2) of the polynomial equations. Everywhere it needs only radius $C_N H_*$. A primitive is required only on the same ball with enough extra incidences for the product rule there. Thus restrictions of an admissible tuple are admissible in each factor. No small globally supported extension of a primitive is assumed.

## 2. Covariance inputs

In these norms we still have
$$
 \begin{aligned}
   N_r^*(\dot C_s:\nabla^2 p)&\lesssim_\ell N_r^*(p),\\
   N_r^*(\nabla p\,\dot C_s q)&\le C_N r^3 N_r^*(p)N_r^*(q),\\
   \sup_{x\in\mathcal B_r^*}
                  \|\nabla p(x)\dot C_s\|_{\infty\to\infty}
                                   &\le C_N r^3 N_r^*(p).           \tag{2}
 \end{aligned}
$$
Here $C_s,M_s$ are from [the shell proof](WILSON_SMOOTH_LINK_SHELLS.md#1-filters). For the last two bounds, $\dot C_s v$ belongs to $C r^3\mathcal B_r^*$ whenever $|v|\le1$, extending the bounded input by zero if needed. The estimates for its first two differences follow from the row sums. A primitive has symbol
$$
                              d\,(-\dot M_s)/\lambda^2 .
$$
This is a polynomial stencil since $\dot M_s$ has a double zero in $\lambda$. Its kernel has size at most $C/r$ by integrating $C |p'|^{-3}|\dot M_s(p')|$ in momentum $p'$. Its support is $O(r)$, hence its absolute row sum is $O(r^3)$. In the product, first apply the bound on the multilinear form of $q$ and send the resulting vector through $\dot C_s$. It supplies a slot with a primitive in $p$. The three free slots distribute over the two forms. The finite multiplicities and symmetrizations are covered by $C_N$.

For the first bound contract using a Gaussian of covariance $\dot C_s$. It has the required smooth estimates as in (6) of the shell calculation. Obtain a Gaussian primitive jointly by the multiplier $d/\lambda$ acting on the transverse Gaussian. Its entry variances are bounded by
$$
                  C\int |\dot M_s(p')| |p'|^{-4}\,d^4p'\le C'
$$
by the fourth-order zero and the high frequency decay there. This construction can equivalently be made by specifying the joint covariance with the indicated multipliers. Applying $d^*$ recovers the Gaussian in mean square. The corresponding construction for the bridge noise $\eta_s$ replaces $|\dot M_s|$ by $M_s(1-M_s)$ and has the same bound. Indeed $1-M_s\le C(r|p'|)^4$ at low frequencies by geometric summation. Over all relevant entries and differences, the maximum after normalization has fixed moments $O_p(\sqrt\ell)$ by Gaussian tails. Thus each Gaussian slot may use the class with a primitive at logarithmic cost. This proves (2).

If on the working chart $|a|,|\Psi|\le A$ with $a=d^*\Psi$, then the real input $M_s a$ belongs to $C A\mathcal B_r^*$ on interior domains. The primitive is $M_s\Psi$ and every field estimate follows by moving one extra difference onto $M_s$. This explains the use of the mixed bounds in the actual law.

## 3. Bare cycles

For the coefficient of $g^n$ in the force from Haar and the determinant on the right of (1) of the local expansion, evaluated in the norm of §1, we have
$$
                    C_N\ell^{C_N} r^{-\min(n-1,3)}
                                             \qquad (2\le n\le N).  \tag{3}
$$
The Haar term follows by degree $n-1$. In a differentiated cycle call the link slot of the derivative distinguished. The remaining $n-1$ log inputs are multilinear. Declare $\min(n-1,3)$ of these inputs free as in (1). Retain the factor $r^{-1}$ from each of them. Leave the multiplier at the distinguished slot and every multiplier with a free input intact, bounding their entries locally by these factors or by constants. There are at most four such multipliers counting the distinguished one. A multiplier may contain several log inputs at the same link.

For each of the other slots use the form $J_T\Lambda D$ in place of $J_T Q_j$, where $Q_j$ is a homogeneous coefficient of $Q$. For $j=1$ this follows from the [primitive product rule](WILSON_PRIMITIVE_GAUGE.md#1-a-product-rule-on-an-open-cube) with the adjoint-curl input, since $J_T d^*=0$. The multiplier $\Lambda$ has bounded entries on bounded offsets. For $j\ge2$ all the terms already end in $D$, with bounded multipliers. This reduction is applied within the chain **after** the variation at the distinguished slot. No primitive is required of that variation.

Between retained slots an arbitrary fixed sequence of the reduced multipliers and $J_T$ kernels therefore costs at most $C_N\ell^{C_N} K_3(x,y)$ including the $J_T$ entering the next retained slot. Indeed only the first $J_T$ lacks a left difference. The other kernels are bounded by $C K_4$, and $K_3*K_4\lesssim_\ell K_3$ over the finite ranges. The resulting cycle now has length at most four, and the absolute sums with its distinguished position fixed are bounded up to logarithms by [the short-cycle argument](WILSON_SHORT_GHOST_CYCLES.md#4-bare-coefficients-on-smooth-inputs). This proves (3). In particular no factor $H_*^{n-4}$ from a long absolute cycle appears.

