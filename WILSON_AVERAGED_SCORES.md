# A volume-uniform score estimate in the actual observation law

27 December 2026 · Proof for review · [Sampled stack](WILSON_AVERAGED_STACK.md) · [Comparison at prescribed regular output](WILSON_CONDITIONAL_CLUSTERING.md)

## 1. Exponential row bound in every finite moment

Take the [sampled isotropic stack](WILSON_AVERAGED_STACK.md#1-statement). At each final link $v$ write $S_v$ for the tangent score of its normalized probability density, in the left frame at the realized output. Write
$$
 C_{vw}(D)=\operatorname{Cov}(S_v,S_w\mid D),\qquad D=(V,U_F)
$$
for any deterministic list $F$ of retained links in the tree section. With $P$ polynomial in $N=2^J$, independent of $p$, for every real $p\ge1$ and $b\ge P$ one has
$$
 \boxed{\displaystyle
      \sup_v\left\|\sum_w e^{d(v,w)/(Pp)}\|C_{vw}(D)\|_{\rm op}
                     \right\|_{L^p(D)}\le P b\,p^5 .}                 \tag{1}
$$
The supremum is **outside** the probability norm. The data including the pins are sampled, with no restriction on their values. No growing period enters $P$.

In the ambient tangent space the score is $b\alpha r(t_v)$ times the orthogonal projection of the polar direction onto the tangent at $V_v$, interpreted as zero at zero mean. Thus
$$
          |S_v|^2\le 2 b\alpha\, b p_v,\qquad
                \||S_v|\|_{L^q}\le C\sqrt{q b},\quad q\ge1,          \tag{2}
$$
by [the normalized pin moment bound](WILSON_FACE_LAPLACE_ORDER.md#3-consequences-for-the-actual-stack). This uses the actual joint law. The score is a function of a bounded stencil of last integrated links and observed data.

For two disjoint stencils let $\Delta$ be the difference, conditional on $D$, of their joint law and the product of their marginals, and $\tau$ its TV distance. On those two laws the fixed data parameters of the scores are identical. From [the separated-set estimate](WILSON_AVERAGED_STACK.md#1-statement),
$\mathbb E\tau\le P e^{-d(v,w)/P}$. For intersecting stencils take $\tau\le1$ using the two score variables themselves and increase $P$. Deterministic entries already revealed cause no difficulty. By Hölder on the variation measure,
$$
 \|C_{vw}\|_{\rm op}\le
       (2\tau)^{1-1/(2p)}\left[
            \int |S_v|^{2p}|S_w|^{2p}\,d(\mu_{\rm joint}+\mu_{\rm product})
                           \right]^{1/(2p)}.
$$
Taking the $p$-th moment, use Cauchy on the two factors. The first costs at most $2(\mathbb E\tau)^{1/(2p)}$ in the final norm since $0\le\tau\le1$. In the integral use Cauchy again and (2), as each individual marginal is correct under both joint distributions after actual averaging. Consequently $\|\|C_{vw}\|_{\rm op}\|_p\le P b p e^{-d(v,w)/(Pp)}$. Minkowski and a four-dimensional shell sum at half the rate give (1).

## 2. Consequences and limitations

For $F$ empty let $\mathcal A_b=-\log I_b$ be the exact final negative log density up to an additive constant. In normal coordinates at the current final links its Hessian is
$$
    (\nabla^2\mathcal A_b)_{vw} =
      \delta_{vw}\,\mathbb E\left[
             b\alpha\, V_v\cdot M_v/D(t_v)\mid V\right] I_3
                            - C_{vw}(V) .                            \tag{3}
$$
Differentiate under the compact integral and use the second derivative of a linear function on the unit three-sphere. In particular (1) also bounds the Hessian rows with a larger polynomial. By Markov at moment $p$ the probability that an unweighted row exceeds $e P b p^5$ is at most $e^{-p}$. There is no assertion of a simultaneous bound on *all* rows independent of volume.

There is additionally an exact estimate for the **average matrix** that needs no high-$b$ threshold. With the left frames identified with $\mathbb R^3$ at each link,
$$
               0\preceq\mathbb E\,C(D)\preceq b\alpha I .
$$
Indeed, condition on the entire parent at the last transition. The scores are independent and centered. Their covariance blocks equal the negative mean Hessian of log likelihood in the sense of left-invariant derivatives, by Haar integration by parts. Along each unit left direction the path is a great circle and the second derivative is $-b\alpha V_v\cdot M_v/D(t_v)$. This gives the upper bound, then total covariance proves the claim. This elementary comparison does not imply (1), where the norm is taken before summing and averaging.

For a bounded smooth reading $f$ of the integrated fields alone, one has
$$
    \nabla_V\mathbb E[f\mid V]=\operatorname{Cov}(f,S\mid V).
$$
Thus the pointwise matrix $C(V)$ controls sensitivity, while (1) controls its rows in the realized distribution. One cannot replace these random rows by their means when multiplying by a test function allowed to concentrate on the worst data. Nor does decay of *conditional* dependence imply decay of the conditional means under the common $V$ law. The unconditioned physical gap remains open.

