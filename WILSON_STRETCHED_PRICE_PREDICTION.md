# Prediction of an elementary Wilson energy at stretched exponential lengths

29 December 2026 · Proposed proof for review · [Charts](WILSON_STRETCHED_WILSON_CHARTS.md) · [Two-point estimate](WILSON_STRETCHED_SCALAR_SPECTRUM.md)

Use $B=\sqrt b$, $g=B^{-1}$, $\delta=10^{-5}$, $t_B=B^\delta$, $S=e^{t_B}$ and $N=\lceil B^{4\delta}\rceil$. Consider the [periodic Gibbs states](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope) of isotropic four-dimensional $SU(2)$ Wilson. For a face $f$ let $X_f=b(1-\operatorname{Re}U_f)$, and use the limiting constants $c_n$ of [the coefficient bounds (2)](WILSON_QUANTITATIVE_JOINT_FLOW.md#1-quantitative-claim). Write
$$
                 c^{(N)}(g)=\sum_{n=0}^N c_n g^n .
$$
Recall $c_0=3/4$ and all odd coefficients vanish.

## 1. Estimate

For $1\le R=2^T\le S^{5/4}$ take a cube of side between $C(N+1)^2 R$ and $S^{3/2}$ with corresponding interior margins about $f$. On the cube use its own rooted section, with the cutoff convention of [the stretched chart theorem](WILSON_STRETCHED_WILSON_CHARTS.md#1-statement-and-schedule). Let
$$
       L_{f,R}=\tfrac12|(d M_T a)_f|^2,\qquad
       d_0(R)=\tfrac32(d M_T^2 C d^*)_{ff},\qquad C=P/\lambda
$$
in the last kernel. For information $\mathcal E$ exterior to the cube and all fixed finite moments we claim
$$
 \boxed{\begin{aligned}
    \|L_{f,R}\|_p&\le C_p R^{-4},\\
    \left\|\mathbb E[X_f-L_{f,R}\mid\mathcal E]
                              +d_0(R)-c^{(N)}(g)\right\|_p
                 &\le C_p B^{-1/2}R^{-4},\\
    \left|\mathbb E X_f-c^{(N)}(g)\right|
                 &\le C S^{-5}.
 \end{aligned}}                                                       \tag{1}
$$
In particular the conditional prediction formula for centered quantities is unchanged in form, with the growing order paying for a larger margin.

## 2. Proof

Use the cutoff $\chi$ of [the growing-order estimate](WILSON_UNIFORM_JOINT_ITERATION.md#1-setup), chosen to be one up to the bound of the chart theorem. Thus $q\le e^{-t_B^3/4}$. The first estimate follows from the chart moment bound. At time zero the single mark Taylor remainder on the cutoff is bounded by $C^{N+1} B^{-N-1+(N+3)/10}$ by analyticity. The cost of omitting the cutoff on $X_f$ is at most $2B^2 q^{1/p}$. Integrate the marked identity with (2) of the growing-order estimate and its direct cutoff term. The sum of the initial and integrated errors is bounded by $e^{-c_p t_B^3}$ for $B$ sufficiently large. The derivative error costs at most
$$
              T\big(e^{-t_B^3}+2B L^6 q^{1/p}\big)
$$
for cube side $L\le S^{3/2}$. The constants in the estimates on inserted fields use the actual degree $N$ as controlled there.

At the terminal time the evaluated positive-order nonconstant contribution is bounded in conditional expectation norm by $B^{-1/2}R^{-4}$. The order-zero part is treated exactly by the real Gaussian bridge. Together with the order-zero constant it gives $L_{f,R}+3/4-d_0(R)$ up to the cutoff, since the integrated covariance is $C_T(1+M_T)=(1-M_T^2)C$. For $1\le n\le N$ even put $P=3+N+T$. The error from replacing the terminal constant at order $n$ by its limit is at most
$$
           B^{-n}(C P)^{300(n+1)}R^{-4}\le B^{-9n/10} R^{-4}
$$
for large $B$, by $C P\le B^{5\delta}$. Their sum is smaller than $B^{-1/2}R^{-4}$. The limiting constant series truncated at $N$ is bounded by the same estimate with $R=1$ and (2) of the coefficient proof. Thus the cost of dropping the cutoff on all constants and on $L_{f,R}$ is $O_p((1+B^{1/5})q^{1/p})$, by the deterministic bound on the normalized curl wherever the reading is defined. This proves the second line. At $R=S^{5/4}$ the cube fits for large $B$, since $N^2$ is polynomial in $B$ and $S^{1/4}$ eventually exceeds every such power. Use $d_0(R)\le C R^{-4}$ and the first line to conclude the last assertion.

## 3. Bounds with a shorter truncation

The same argument gives an explicit bound for every integer $0\le m<N$:
$$
 \left|\mathbb E X_f-\sum_{n=0}^m c_n B^{-n}\right|
       \le C S^{-5}
        + C B^{-m-1}\big(C(4+m)\big)^{300(m+2)} .
$$
Indeed the majorants $B^{-n}(C(3+n))^{300(n+1)}$ in the coefficient estimate have successive ratio bounded by $C' B^{-1}(4+n)^{300}$, which is at most $1/2$ through order $N$ for large $B$. One can keep the next nonzero even order by starting the omitted sum there. These estimates do not determine effects at scale $e^{-c b}$.

