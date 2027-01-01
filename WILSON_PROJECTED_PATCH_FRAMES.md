# Color frames with asymptotically optimal energy on a fixed patch

27 December 2026 · Proof for review · [Local curl law](WILSON_LOCAL_CURL_LIMIT.md) · [Cycle trace](WILSON_CYCLE_COVARIANCE_TRACE.md) · [Joining the frames](WILSON_OVERLAPPING_COLOR_FRAMES.md)

## 1. A frame close to the coordinate paths

Use the [ordinary Wilson limit](WILSON_LOCAL_CURL_LIMIT.md#1-statement) on arbitrary growing rectangles. In $d=3$ spatial directions of a slice, or all $d=4$ directions, take a patch $Q$ of radius $s$ in maximum distance about $y$, so $l=2s+1$ sites per side. Denote by $P(x,y)$ the adjoint transport from the frame at $y$ to that at $x$. Use the inverse of the quaternion path from $y$ to $x$ in increasing coordinate order. Thus the matrix acts on color vectors at $y$. There are orthogonal matrices $A_s(x,y)$ for $x\in Q$, depending on the links in $Q$ by one translation-covariant rule, with
$$
 \begin{aligned}
  \limsup_{b\to\infty}\ \max_{x\in Q}
       b\,\mathbb E\|A_s(x,y)-P(x,y)\|_{\rm HS}^2
                                   &\le C s\log(2s),\\
  \lim_{b\to\infty}\frac b{3 l^d}\sum_{e=xx'\subset Q}
       \mathbb E\|A_s(x,y)-\operatorname{Ad}_{U_e} A_s(x',y)\|_{\rm HS}^2
                                   &=8\,\operatorname{Tr} C_l^\infty/l^d .
 \end{aligned}                                                         \tag{1}
$$
The right side of the second line tends to $a=8(d-1)G_4$ as $s\to\infty$ by [the cycle trace (1)](WILSON_CYCLE_COVARIANCE_TRACE.md#1-the-compressed-covariance). The first line has $s$ fixed during the limsup and the same constant for all $s$.

## 2. Construction by the open projection

Write $p_x$ for the path product from $y$ to $x$ just specified and put
$$
              a_e=\sqrt b\,\operatorname{Im}(p_x U_e p_{x'}^{-1}).
$$
These variables have bounded moments of all fixed orders for fixed $s$. Let $D h=h_{x'}-h_x$ on a scalar positive edge, and $\Pi$ the orthogonal projection onto $\ker D^*$ on the patch. Use three copies and take $h$ satisfying
$$
        D h=(I-\Pi)a,\qquad h_y=0,\qquad
        g_x=\exp(h_x/\sqrt b)p_x,\quad A_s(x,y)=\operatorname{Ad}_{g_x^{-1}} .
$$
These are genuine rotations and are covariant at both endpoints. The paths are prefix consistent, so $a$ is zero on every path from $y$ used for this tree. Therefore $h_x$ is the negative oriented sum of $\Pi a$ along that path.

In the frames $g$, the scaled imaginary parts on edges equal $\Pi a+o(1)$ in each fixed moment norm. This follows from Taylor expansion of the two exponentials with bounded quadratic remainder and the bounds in [the rooted calculation §2](WILSON_LOCAL_CURL_LIMIT.md#2-the-rooted-identities-in-the-limit). In the initial tree frames the curl of $a$ is the scaled rooted face list up to the same vanishing error. On an open cubical patch, a link cochain of zero curl is a gradient by path reduction. Thus $\Pi a$ is a fixed linear function of that curl. By the local limit and its §4, $\Pi a$ converges in law and moments to three independent centered Gaussian lists with covariance $C_l^\infty$, the cycle-projected restriction of the infinite potential. The full four-dimensional potential restricted to the slice gives precisely the spatial curls when $d=3$.

For any unit quaternion $q$ one has $\|I-\operatorname{Ad}_q\|_{\rm HS}^2=8|\operatorname{Im}q|^2$ from the two-dimensional rotation perpendicular to its axis. The second line of (1) follows by taking $q=g_x U_e g_{x'}^{-1}$. For the first it suffices to bound the limiting expectation of $|h_x|^2$ by $C s\log(2s)$, since the same formula for the exponential bounds the squared matrix change by $8|h_x|^2/b$.

## 3. Controlling a segment in the projected field

For one color let $\Delta_1=d_1^*d_1+D D^*$ on the open patch, where $d_1$ takes curls just on its internal plaquettes. This matrix is positive definite since the curl kernel consists of gradients. We have
$$
                   C_l^\infty\preceq\Pi\Delta_1^{-1}\Pi
                                            \preceq\Delta_1^{-1}.     \tag{2}
$$
For a test $u$ take its cycle projection and extend that by zero to an infinite four-dimensional edge array $w$. It is divergence free. Its pairing with the infinite covariance is
$$
          \int |\widehat w|^2/\omega=
               \sup_{z\text{ of finite support}}
                                 (2\langle w,z\rangle-\|d_1 z\|^2).
$$
In fact completing the square proves the upper bound. For the other direction the optimizer $\widehat w/\omega$ cut off to $\omega\ge\alpha$ is square-integrable and may be approximated in $L^2$ by Fourier polynomials. Then take $\alpha\downarrow0$ using integrability. Discard the curl cost off the patch, obtaining at most the supremum with the whole open edge array variable. Its gradient part is irrelevant. The remaining supremum equals the first majorant of (2). The projection commutes with the inverse by the curl-gradient identity, giving the last inequality.

In any component $i$, $\Delta_1$ is the sum of scalar one-dimensional Laplacians, Dirichlet in direction $i$ on the $l-1$ edge positions and free-end on the $l$ positions in the other directions. Indeed in a tensor array the cross terms cancel between the two products in $\Delta_1$ and the one-dimensional incidence gives the two indicated orders of multiplication. On a signed straight segment of length $j$ in direction $i$, writing $v$ for its unit-coefficient edge array,
$$
      \langle v,e^{-t\Delta_1}v\rangle
           \le C j\, e^{-ct/l^2}
                           \big((1+t)^{-1/2}+l^{-1}\big)^{d-1}.
$$
Use the first Dirichlet eigenvalue $4\sin^2(\pi/(2l))$ for the moving coordinate, and the [folded line bound](WILSON_FOUR_DIMENSIONAL_GREEN.md#1-free-ends) on the diagonal for the others. Integration from zero to infinity costs at most $C j\log(2l)$ for $d=3,4$, by splitting at $l^2$. Each path uses at most $d$ such segments. Cauchy, (2) and the three color copies give the required moment of $h_x$ and prove (1).
