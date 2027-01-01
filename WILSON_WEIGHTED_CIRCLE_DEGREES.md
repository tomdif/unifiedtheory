# A weighted derivative bound by total frequency on a product of circles

27 December 2026 · Proof for review · [Wilson application](WILSON_PREDICTABLE_SLICE_GRADIENTS.md)

## 1. Result

On the product of any finite number of circles use independent weights proportional to
$$
                 \exp(\phi_i(t)),\qquad
              \phi_i(t)=u_i\cos t+v_i\sin t,\quad u_i^2+v_i^2\le r^2 ,
$$
where $r\ge0$. Write $\partial_i$ for the ordinary angle derivative. Let $p$ be a complex vector-valued trigonometric polynomial supported on $\sum_i |k_i|\le d$, $d$ a nonnegative integer. All norms in this note integrate against the indicated product probability. Then
$$
 \boxed{\displaystyle
    \left(\sum_i\|\partial_i p\|_2^2\right)^{1/2}
                       \le (d+2\sqrt{2dr})\,\|p\|_2.}                \tag{1}
$$
The coefficient depends on total frequency, including multiplicities, even if the list of slots used somewhere in the polynomial is arbitrarily long. One may keep the individual total-frequency contributions as in (5).

## 2. A trace identity in one variable

Write $D=\partial_t$ on smooth functions with adjoint $D^*=-D-\phi'$. For a finite-dimensional smooth invariant subspace $V$ of $D$ with orthogonal projection $P$,
$$
  \boxed{\displaystyle
      \|(I-P)D^*P\|_{\rm HS}^2
          =\operatorname{tr}_V P[D,D^*]P
          =\operatorname{tr}_V P(-\phi'')P\le r\dim V.}              \tag{2}
$$
Indeed in an orthonormal basis of $V$, the first difference of squared norms is $\sum (\|D^* e\|^2-\|D e\|^2)$. The compressed parts cancel as a finite matrix and its adjoint. There is no outside contribution from $D$ on $V$. The commutator is computed directly on smooth functions. All statements involving a compressed unbounded operator here concern its action on those finite spans or its bounded adjoint there.

Let $V_j$ consist of the usual trigonometric polynomials of degree at most $j$. Set $V_{-1}=0$ and $H_j=V_j\ominus V_{j-1}$ in the **weighted** space. Apart from $H_0$ of dimension one all blocks have dimension two. We have
$$
        D H_j\subset H_j\oplus H_{j-1}\quad(j\ge1),\qquad D H_0=0 .
$$
Invariance gives the upper degree. For the lower one use $D^* V_{j-2}\subset V_{j-1}$, since $\phi'$ has frequency one. Write the two blocks of $D$ out of $H_j$ as $A_j$ into $H_j$ and $B_j$ into $H_{j-1}$. Then
$$
          \|A_j\|\le j+\sqrt{2jr},\qquad
          \|B_j\|\le\sqrt{(2j-1)r}.                                \tag{3}
$$
The second bound follows from (2) at $V_{j-1}$ by adjoints. For the first, the induced derivative on $V_j/V_{j-1}$ has eigenvalues $ij,-ij$ where $i=\sqrt{-1}$. Choose a unit eigenvector $u$ of $A_j$ and complete it to an orthonormal basis of $H_j$. Thus $A_j$ is triangular with those diagonal entries. The subspace $V_{j-1}\oplus\mathbb C u$ is invariant under $D$ and has dimension $2j$. By (2) the one off-diagonal entry of $A_j$ has absolute value at most $\sqrt{2jr}$, as it maps the remaining unit vector into that invariant subspace after projection. This proves (3).

## 3. Tensorization

The weighted tensor expansion is $p=\sum_{|m|_1\le d}p_m$ with $p_m\in\bigotimes_i H_{m_i}^{(i)}$ for each scalar component. The subspace with that support is unchanged from the ordinary total-frequency cutoff, since both are sums of tensor products of the nested $V_j^{(i)}$. Different $p_m$ are orthogonal. For each fixed $i$, split $\partial_i$ into its block-preserving part and its degree-lowering part. Within either part, different $m$ have orthogonal outputs. By (3) and the triangle inequality in the Hilbert sum over $i$,
$$
 \begin{aligned}
  \left(\sum_i\|\partial_i p\|_2^2\right)^{1/2}
  &\le
    \left(\sum_m\sum_i(m_i+\sqrt{2m_i r})^2\|p_m\|_2^2\right)^{1/2}\\
  &\quad + \left(\sum_m 2r |m|_1\|p_m\|_2^2\right)^{1/2}\\
  &\le\left(\sum_m |m|_1^2\|p_m\|_2^2\right)^{1/2}
                     +2\left(\sum_m 2r |m|_1\|p_m\|_2^2\right)^{1/2}.
 \end{aligned}                                                        \tag{4}
$$
This proves (1). A squared version with separated frequency budgets is
$$
             \sum_i\|\partial_i p\|_2^2
                  \le\sum_m(2|m|_1^2+16 r|m|_1)\|p_m\|_2^2 .          \tag{5}
$$

## 4. Divergence and dependence on earlier variables

For a smooth real field $a=(a_i)_i$, let $\operatorname{div}_w a=\sum_i(\partial_i+\phi'_i)a_i$. Two integrations by parts give
$$
       \|\operatorname{div}_w a\|_2^2
          =\sum_{i,j}\langle\partial_j a_i,\partial_i a_j\rangle
                                        -\sum_i\int\phi_i''|a_i|^2 . \tag{6}
$$
Indeed move $\partial_i+\phi'_i$ to $-\partial_i$, commute it through $\partial_j+\phi'_j$ with the derivative of the multiplication term, then integrate back. For complex fields take conjugates in the inner product or apply the real result to both parts.

Take an ordered partition of the variables into batches. For $i$ in a batch let $a_i$ have arbitrary dependence on earlier batches, none on later ones, and total frequency at most $d$ in **its own batch**, for each fixed earlier list. The terms in (6) between different batches vanish since one derivative is zero. Apply Cauchy between the two derivatives within a batch and (1) to all its components at fixed earlier coordinates. After integration,
$$
      \boxed{\displaystyle
         \|\operatorname{div}_w a\|_2^2
           \le [r+(d+2\sqrt{2dr})^2]\sum_i\|a_i\|_2^2 .}             \tag{7}
$$
Only derivatives in the current batch are needed. The result extends to measurable square-integrable dependence on earlier variables by smooth approximation of finitely many coefficients, or directly by conditional orthogonality. For the latter argument the weighted divergence within each batch has conditional mean zero given earlier variables, and is measurable through the end of that batch. Their squared norms therefore add. The same assertion holds when the whole construction is conditional on arbitrary external data determining the weights and the order. No lower bound on the individual tilt amplitudes is needed.
