# Variance of the transported Wilson score on a physical box

28 December 2026 · Analytic proof for review · [Shared anchors](WILSON_MATCHED_TRANSPORT.md) · [Local application](WILSON_LOCAL_FORCE_ROTATION.md)

## 1. Row bound

Use the [matched transport and cutoffs](WILSON_MATCHED_TRANSPORT.md#2-a-correction-with-a-matched-diagonal), $s=\lfloor\beta^{3/10}\rfloor$, $c\beta\le\log R\le C\beta$, periods greater than $4R+8$. Use the joint sampling of [the local compatibility test](WILSON_LOCAL_FORCE_COMPATIBILITY.md#1-sampling-many-remote-sites), assuming (2) there but **no** residual hypothesis. For an input slot $k$ use the left-frame force $X_k=\sqrt\beta D_k S$ in its own tail frame. For a given root and output slot $l$ in the working ball, write
$$
      Y_l=\sum_{k\parallel l}g_{lk}\psi_k T_k X_k .
$$
If $l$ is chosen deterministically per root or sampled from any field-independent list for that root, then
$$
          \boxed{\displaystyle
                \mathbb E_* |Y_l|^2
                     \le C(1+\log\beta+\beta/s^2).}                \tag{1}
$$
Replacing the scalar Green kernel by any deterministic coefficients of uniformly bounded row squared sum gives $O(1)$ instead, by [the ordered estimate](WILSON_ORDERED_FORCE_SUMS.md#1-a-triangular-integration-by-parts). Indeed partition into a fixed number of separated classes in sum-distance order as in §2 there. The same argument works with 16 input paths per slot. This latter observation will be used on differentiated kernels. The undifferentiated row has squared sum of order up to $\log R=O(\beta)$. Reducing this by a power in (1) is important.

## 2. A divergence estimate retaining the order of derivatives

For one component fix a unit root vector $h$. Define a configuration vector field $V$ with left-frame components $V_k=g_{lk}\psi_k T_k^\top h$ on this orientation and zero otherwise. Put $a_k=(1+|x_l-x_k|)^{-2}$ on the working support, zero outside, so $|V_k|\le C a_k$. Since $T_k$ omits $k$, the round product divergence vanishes. For a scalar weight $f$ the adjoint divergence in Wilson probability satisfies
$$
             \sqrt\beta f\, h\cdot Y_l
                      = D^*(f V)+D f[V] .                          \tag{2}
$$
Apply the weighted divergence square identity in the [local smoothing argument](WILSON_LOCAL_COLOR_SMOOTHING.md#3-testing-with-a-cutoff-inside-the-divergence) on the full product of unit spheres,
$$
  \|D^*(fV)\|^2=
       \mathbb E\operatorname{tr}((\nabla(fV))^2)
       +\mathbb E f^2\big(2|V|^2+\beta\,\operatorname{Hess} S[V,V]\big).
$$
Here the first trace pairs each derivative with its **reversed** derivative. This identity follows by integrating the two divergences by parts and commuting the two covariant derivatives, which adds the Ricci tensor and the weight Hessian. The trace is not replaced by a sum of all squared derivatives.

For cross slots $j,k$, $\|\nabla_j V_k\|\le C a_k$ with the tube support of [the configuration derivative estimates](WILSON_MATCHED_TRANSPORT.md#3-spatial-and-configuration-derivatives). On the same slot there is only the connection term and it obeys this bound too. Thus
$$
 \begin{aligned}
   |\operatorname{tr}((\nabla V)^2)|+|V|^2
                      &\le C\sum a_k^2\le C\log(2+R),\\
   |(\nabla_V V)_k|&\le C a_k,\qquad
       \sum_k a_k^2/w_k\le C .
 \end{aligned}                                                       \tag{3}
$$
The first line uses bounded separation whenever both derivatives can occur. The second uses the bounded inverse-square sum along the tubes, and [the weighted Green row summation](WILSON_GREEN_KERNEL_BOUNDS.md#2-energy-of-the-commutator). In the trace expansion the remaining terms are $2f\,df[\nabla_V V]$ and $(df[V])^2$. By (3) and Young's inequality they cost at most $C(f^2+\sum_k w_k |D_k f|^2)$. The last term of (2) obeys the analogous squared bound.

Consequently after squaring (2), dividing by $\beta$, summing over the components of $f_i$, and normalizing as in the selecting law, the contribution other than the action Hessian is $O(1)$ by the assumed derivative budget and $\log R=O(\beta)$. The formula first holds for smooth weights and extends by Sobolev approximation at each fixed mesh.

## 3. Only opposite slots enter the action Hessian

For one face affecting this orientation let $k,j$ be its two parallel slots and $U$ the side link carrying the tail of $j$ back to the tail of $k$. Under the product geodesic with initial velocity $V$, its scalar trace part, up to cyclic ordering, is
$$
           \operatorname{Re}(\exp(t v) Q\exp(-t u)),\qquad
             v=V_k,\qquad u=\operatorname{Ad}_U V_j ,
$$
where $Q$ is the initial holonomy with this base. The price second derivative is bounded above by
$$
                         C|v-u|^2+C S_p(|v|^2+|u|^2).              \tag{4}
$$
Indeed the real part of $Q$ multiplies $|v-u|^2$ in that derivative. The remaining term is bounded by $2|\operatorname{Im}Q|\,|v\times u|$, and $|v\times u|\le |v|\,|u-v|$. Use $|\operatorname{Im}Q|^2\le2S_p$ and Young's inequality.

The squared differences of the deterministic coefficients $g_{lk}\psi_k$ across these pairs sum to $O(1)$. For $G_\infty$ itself the squared gradient sum is finite by the Fourier multiplier, whose square after a first difference is $O(|p|^{-2})$ near zero. The cutoff variation adds at most $C R^{-2}\log(2+R)$. Include the pairs straddling the support using its zero extension. For the remaining differences in (4), [spatial coherence](WILSON_MATCHED_TRANSPORT.md#3-spatial-and-configuration-derivatives) gives $C/s$ in norm away from marked sites, and the trivial constant at the others. The same bounds squared apply to $S_p$, since unit plaquettes are included in the marking rule. Thus on the [simultaneous sparse-strip event](WILSON_SPARSE_ROUGH_STRIPS.md#4-two-uses-of-the-common-event),
$$
       \operatorname{Hess} S[V,V]\le
         C\left(1+\frac{\log(2+R)}{s^2}
              +\log(2+\beta)+\frac{\log(2+R)}{\beta^2}\right).
$$
Everywhere the Hessian costs at most $C\log(2+R)$ by the finite stencil and (3), so the selected exceptional contribution is negligible. This proves (1) after summing over three choices of $h$. In particular for any fixed list of output offsets one has
$$
                     |Y_l|/s=o_{\Pr_*}(1)
$$
since $\beta/s^4\to0$. The bound is for a particular signed row, not a supremum over field-dependent output indices.
