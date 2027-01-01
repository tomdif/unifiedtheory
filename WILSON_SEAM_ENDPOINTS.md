# Controlling both ends of the signed Wilson integral

31 December 2026 (New York) · Proof for review, with a conditional upper endpoint · [Trace bound](WILSON_SEAM_CONTRAST.md) · [Fluctuations](WILSON_SEAM_FLUCTUATIONS.md) · [Boundary estimate](WILSON_BOUNDARY_WARD.md) · [Repeated steps](WILSON_REPEATED_STEPS.md) · [Interior comparison](WILSON_INTERIOR_RING_BOUND.md) · [Checks](scripts/check_wilson_seam_endpoints.py) · [Record](data/wilson_seam_endpoints.json) · [Lean](UnifiedTheory/Audit/WilsonSeamEndpoints.lean)

## 1. The remaining interval

On the ordinary periodic $SU(2)$ Wilson torus let the time period be $N$, each spatial period $n=2N$, $S=n^3$, $m=N/2$ and $b\asymp\log N$. Take $128\mid N$ for the upper endpoint. Use probability Haar and the coefficient of the half-trace. On steps $0,m$ change the temporal plaquettes in $d$ spatial directions to coefficients $g,h$, leaving the others at $b$. For $d=2$ the unchanged direction is the first. Let $\mu^{(d)}(g,h)$ be the mean half-trace on step zero in a changed direction and set
$$
    \Delta_d(g)=\mu^{(d)}(g,b)-\mu^{(d)}(g,g),\qquad
    W^{(d)}=2dS\int_0^b\Delta_d(g)\,dg .
$$
The [one-box identities (5)–(7)](WILSON_SEAM_CONTRAST.md#3-a-signed-integral-of-ordinary-means) give $\log\operatorname{Tr}Q^N\le W^{(3)}$ for the Perron-normalized ordinary transfer $Q$, and $|W^{(3)}-W^{(2)}|=o(N^{-k})$ for every fixed $k$. This compares the **full** integrals. There is no pointwise comparison of the two paths in that argument.

Use cutoffs
$$
 v_N=\frac{N^{-3/2}}{b},\qquad u_N=b^{1/3}N^{-3/4},\qquad
 w_N=\frac{b^{\gamma/2} N^{1/80}}{\sqrt S}.
$$
We obtain the following lower-end bounds in the actual modified ensembles,
$$
 \boxed{\begin{aligned}
    32 N^3\int_0^{v_N}|\Delta_2(g)|\,dg &\le C/b,\\
    48 N^3\int_0^{u_N}|\Delta_3(g)|\,dg &\le C b^{-1/6}\log(2b).
 \end{aligned}}                                                   \tag{1}
$$
The second line uses the local quadratic Ward estimate. An elementary version at $u=N^{-3/4}$ costs $O(1/b)$ without that estimate. Neither line uses reference concentration.

For the upper end impose the [hypotheses of the fluctuation argument](WILSON_SEAM_FLUCTUATIONS.md#1-part-of-the-signed-integral-can-be-evaluated), in particular the central pressure and transfer inputs, the small-source estimate at exponent $\gamma$ and the quantitative opposite-slab comparison S1 on the actual reference. Then
$$
 \boxed{\begin{aligned}
   W^{(3)}
     &=32N^3\int_{v_N}^{b-w_N}\Delta_2(g)\,dg+o(1)\\
     &=48N^3\int_{u_N}^{b-w_N}\Delta_3(g)\,dg+o(1).
 \end{aligned}}                                                   \tag{2}
$$
The two formulas allow different lower cutoffs and the same upper cutoff. The upper endpoint estimate controls a signed integral. Absolute values there would require another argument.

## 2. Four matchings when one direction stays at full strength

Fix the two spatial fields at step zero. At $g=0$ the temporal links there form independent chains of unit quaternions, one per point in a transverse $n\times n$ torus. Each chain is a cycle of length $n$ with coupling $b$ and orthogonal rotations on the edges. Write $\mathbb E_0$ for this conditional spin law. All estimates in this section are uniform in the fixed fields.

First consider one chain and sites at shorter distance $1\le l\le n/2$. Place its twist $O$ on the longer arc by changes of coordinates. The joint density in the resulting frames is
$$
  k_b^{(l)}(x,y)
     \frac{k_b^{(n-l)}(y,Ox)}{\int k_b^{(n)}(z,Oz)\,dz}
$$
relative to product probability area on $S^3$, with the [normalized kernel of (6)](WILSON_SEAM_CONTRAST.md#4-leaving-a-complete-direction-at-full-strength). The ratio following the short kernel differs from one by at most $4\epsilon$, where
$$
       \epsilon=9b^{3/2}e^{-(n/2-2)/(4000b)}\le1/2
$$
for large $N$. Indeed the numerator and denominator both lie within $\epsilon$ of one. Any two unit linear readings at these sites have product expectation bounded in modulus by
$$
                 e^{-l/(4000b)}+4\epsilon .                       \tag{3}
$$
For the short kernel alone this follows from its contraction on mean-zero functions and the $L^2$ bound one for each linear reading. The density error costs at most $4\epsilon$ by integration. The bound also holds at $l=0$. The sum over the second site is $O(b)$ since $n\epsilon=o(1)$.

On a transverse edge $e$ joining two chains write $A_e=\sum_{i=1}^n s_i^\top O_i t_i$ for the sum of the changed plaquette half-traces at that edge. Here $s,t$ are the two chains. Reversing the sign of the entire first chain gives mean zero. Conditional on the second chain the terms are unit linear readings of the first. Equation (3) gives
$$
     |A_e|\le n,\qquad \mathbb E_0 A_e=0,\qquad
                          \mathbb E_0 A_e^2\le C n b.             \tag{4}
$$

Put $L=\sum_e A_e$ and $K(g)=\log\mathbb E_0 e^{g L}$. Partition the transverse edges by direction and parity of the starting coordinate in that direction. Even $n$ gives four perfect matchings. The variables **within** one matching are independent. For $0\le g\le 1/(8n)$ the bound $e^x\le1+x+2x^2$ on $[-1,1]$ gives $\log\mathbb E_0 e^{8g A_e}\le Cnbg^2$. Apply Hölder across the four matchings and independence inside each to get
$$
       0\le K(2g)\le\tfrac14\sum_e\log\mathbb E_0 e^{8gA_e}
                        \le C S b g^2.
$$
The lower bound is Jensen. Since $K(0)=K'(0)=0$, convexity yields $0\le K'(g)\le (K(2g)-K(g))/g\le C S b g$ for $g>0$. This is the conditional expected sum in the modified law. Average under the true exterior law with arbitrary opposite coefficient $h\in[0,b]$ and divide by $2S$. Thus both means are in $[0,C b g]$ and
$$
       32 N^3\int_0^v |\Delta_2(g)|\,dg\le C S b v^2
                  \quad(0\le v\le 1/(8n)).                       \tag{5}
$$
Taking $v=v_N$ proves the first line of (1).

## 3. The first field-dependent term with all three directions varied

Let $X,Y$ be the adjacent spatial fields at step zero. Write $C_g(X,Y)$ for the spin integral on this one step with all three directions varied. For a spatial unit square $f$ let $W_f(X),W_f(Y)$ denote the two half-traces. Uniformly in $X,Y$ there is a scalar polynomial $P_N$ independent of the fields such that
$$
   \partial_g\log C_g(X,Y)
    = P_N(g)+\frac{g^3}{16}\sum_f W_f(X)W_f(Y)+O(Sg^5)
                           \qquad(0\le g\le 1/1024).               \tag{6}
$$
The sum has $3S$ squares, counted without repetitions of orientation.

Indeed the [common disk estimate (6)](WILSON_SEAM_WINDINGS.md#31-a-common-disk) gives an analytic logarithm bounded by $S$ at $|g|\le 1/512$ for every field. The even spatial periods make the spin graph bipartite, so the logarithm is even by reversing all spins on one color. Cauchy's estimate gives the indicated tail for the derivative from degrees six onward. Up to degree four, any monomial with forest support is independent of the fields by successively absorbing the rotations in a change of spin coordinates. For $n>4$ the only other support is a unit square traversed once. Every proper nonempty subset of its edges has a leaf and the corresponding product mean vanishes at zero coupling. Consequently the mixed coefficient in the logarithm is the ordinary product mean. The $4!$ orderings cancel the factorial in the exponential.

Each spin enters twice, with second moment $I_4/4$. Integration around the square gives $\operatorname{tr}(O_1 O_2 O_3 O_4)/4^4$, transposing for edges traversed backward. The product acts on quaternions by $s\mapsto A s\overline B$ for the two holonomies. Its real trace is $4\operatorname{Re}(A)\operatorname{Re}(B)$, as seen by summing the diagonal entries on $1,i,j,k$. This gives $W_f(X)W_f(Y)/64$ in degree four, and proves (6) after differentiation.

Put $D_h(f)=\mathbb E_{g,h}[W_f(X)W_f(Y)]$. Only the first step has been integrated in (6). Taking its expectation in the actual law at $(g,h)$ recovers $3S\mu^{(3)}(g,h)$. Subtraction gives
$$
    \Delta_3(g)=\frac{g^3}{16}\frac1{3S}
                   \sum_f[D_b(f)-D_g(f)]+O(g^5).                 \tag{7}
$$
In either ensemble the [spatial crossing estimate (5)](WILSON_SEAM_WINDINGS.md#2-a-spatial-one-tick-bound-without-any-period-factor) gives $\|1-W_f\|_2\le C/b$, since $2(1-W_f)$ is the squared quaternion chord. It applies also for unequal step coefficients because the transfer used there is spatial and the law remains homogeneous in that direction. Thus $|D_h(f)-1|\le C/b$ and
$$
            48N^3\int_0^u |\Delta_3(g)|\,dg
                   \le C S(u^4/b+u^6)                            \tag{8}
$$
through $u=1/1024$. This already suffices at $u=N^{-3/4}$.

## 4. Cancellation of the leading spatial price

We can sharpen (8) using precisely the [first boundary Ward estimate (2)](WILSON_BOUNDARY_WARD.md#1-conclusion). For $h=b$ take step zero as the only selected step. For $h=g$ select both steps. At either field $X$ or $Y$ use the inward ordinary side of that field, away from step zero. Take a dyadic $R$ comparable to $b^{1/4}$ with $R\le b^{1/4}$. Each patch embeds and avoids the opposite step since $R=o(N)$. Apply the estimate with $p=q=f$ to each squared color component, then sum the three identities. The full-law adjoint terms integrate to zero against the constant one. The common Maxwell term depends only on the free half-space stencil and the face, so for $A=X,Y$ we have
$$
    \mathbb E_{g,h}(1-W_f(A)^2)
        =\frac{c_{A,f}}{b}
               +O\big(b^{-3/2}\log(2b)\big),\qquad h=b,g.          \tag{9}
$$
Here $1-W_f^2$ is the squared imaginary part of the holonomy and the scaled quadratic in the Ward estimate includes $b$. Its remainder before division by $b$ is $O(R^{-3}+b^{-1/2}\log(2R))$. Using the same inward patch in both laws is essential.

For $x=W_f(X),y=W_f(Y)$ use the exact identity
$$
    xy=1-\tfrac12[(1-x^2)+(1-y^2)]-\tfrac12(x-y)^2 .
$$
The mean of the last nonnegative cost is at most $\mathbb E[(1-x)^2+(1-y)^2]\le C/b^2$ by the same spatial crossing estimate. Thus in both $D_h(f)$ the constant is $1-(c_{X,f}+c_{Y,f})/(2b)$ up to $O(b^{-3/2}\log(2b))$. This cancels in (7). We conclude
$$
     48N^3\int_0^u|\Delta_3(g)|\,dg
                \le C S\left(u^4 b^{-3/2}\log(2b)+u^6\right)
                    \qquad (0\le u\le 1/1024).                   \tag{10}
$$
At $u_N$ the right side is $O(b^{-1/6}\log(2b)+b^2N^{-3/2})$. This proves (1). More generally any $u=o(N^{-3/4}b^{3/8}/\log^{1/4}(2b))$ works. The use of a weak-step Ward estimate here is local to the lower endpoint.

## 5. Joining the two bounds and the open estimate

For $d=2$ the [two-step fluctuation estimate (2)](WILSON_SEAM_FLUCTUATIONS.md#1-part-of-the-signed-integral-can-be-evaluated) gives
$$
      0\le 2d S\int_{b-w_N}^b \Delta_d(g)\,dg
                         \le N^{-.001+o(1)}.                      \tag{11}
$$
For $d=3$ use the same proof with $X_{j,x}$ the sum over all three temporal orientations. This changes sup bounds and squared source norms by bounded factors and keeps every support, polynomial cancellation and site graph unchanged. The source estimate there includes all orientations. The variance in the exponential expansion is now that of the new sum. It cancels in the same log ratio. Reflection across the two equal intervening strips still gives the nonnegative sign. This proves (11) for the other path. Combine (1), (11) and the full-integral comparison to obtain (2).

Consequently, under the stated assumptions, the [open sufficient bound (2)](WILSON_SEAM_CONTRAST.md#1-two-measurements-on-a-single-box) is equivalent to
$$
  \boxed{\displaystyle
      \limsup_{\rm mesh} N^3\int_{u_N}^{b-w_N}
                      [\mu^{(3)}(g,b)-\mu^{(3)}(g,g)]\,dg
                            \le \frac{2903}{1500000}.}             \tag{12}
$$
The factor is exact since $48(2903/1500000)=32(.002903)$. This is at one fixed physical size $N/D_{\rm mesh}\to P_*>0$ along the common coefficients for every sufficiently large fixed reference, taking the mesh limit first. Under the [additional sector, sampling and reconstruction hypotheses](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test), (12) would imply selected mass at least $.02726/P_*$. Replacing $2903$ with $2898$ would give $.08376/P_*$.

**Unproved step.** The bulk of the bare interval is still in (12). Neither an integral estimate with the stated small constant nor an estimate on every fixed internal subinterval follows from the endpoint arguments. The latter would in any case be stronger than needed if it discarded cancellations. No step here constructs a continuum field or proves S1.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_seam_endpoints.py | diff -u data/wilson_seam_endpoints.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_seam_endpoints.py --lean
~~~

The finite tests check 128 quaternion squares by exact second-moment integration, 108 two-state twisted-cycle correlations, 60 perfect matchings and both threshold identities. The two-state check illustrates the normalization of the two arcs. The proof for $S^3$ uses the kernel estimate. The Lean file covers fifteen finite deductions. The combined replay checks the finite algebra only, leaving the transfer, Ward and limiting arguments for mathematical review.
