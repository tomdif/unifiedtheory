# Smoothing the color vector at the single-link scale on small-action boxes

28 December 2026 · Analytic proof for review · [Unrestricted smoothing](WILSON_WEIGHTED_COLOR_CHARGE.md) · [Logarithmic bound](WILSON_LOGARITHMIC_CHARGE.md)

## 1. The localized inequality

Use the unit $S^3$ metric for each link, $S=\beta\sum_p(1-\operatorname{Re}P_p)$ and Wilson adjoints. Take $l\to\infty$ with $l^2=o(\beta)$. Write $B_s$ for the cube of maximum radius $s$ about the starting vertex of a marked link $i$. Work on full tori with enough room for $B_{4l+4}$. Let $F$ be the positive links based in $B_{2l}$. Set
$$
 L=\sum_{k\in F}D_k^* D_k,\qquad t=6\beta,\qquad f=t(L+t)^{-1}c
$$
for any real color triple $c$. This is an unweighted resolvent acting on the free coordinates with the others held fixed. Suppose $R>10l$ and use the weights
$$
 w_k=1+\min(|x_k-x_i|^2,R^2),\qquad
 b_k=\sqrt{m^2+|x_k-x_i|^2}-(m-1),\qquad \omega_k=b_k^2
                         \quad(k\in F)
$$
for a fixed parameter $m\ge1$. Then $1\le\omega_k\le w_k$. For fixed $0<\delta<1$, choose a smooth cutoff $0\le\chi\le1$ equal to one when $\sum_{p\in B_{4l}}S_p\le\delta^2$ and zero when the sum reaches $2\delta^2$ or more. Here $S_p=1-\operatorname{Re}P_p$, with faces indexed by base. We have
$$
 \boxed{\begin{gathered}
 A=\sum_{k\in F} w_k\|Q_k c\|^2,\qquad
 \|c-f\|^2\le C A,\qquad \sum_{k\in F}\|D_k f\|^2\le C\beta A,\\
 [1-C(\delta+m^{-1})-o(1)]
        \mathbb E\chi^2\sum_{k\in F}\omega_k |D_k f|^2
                                    \le (6+o(1))\beta A .
 \end{gathered}}                                                     \tag{1}
$$
The $o(1)$ is uniform in $c$ for fixed $\delta,m$ and the indicated size range. The first two estimates follow from [the unweighted comparison](WILSON_LINK_RESOLVENT_COMPARISON.md#1-statement), since $(x/(x+t))^2$ and $x t/(x+t)^2$ are bounded by $C x/(x+14\beta)$ for $x\ge0$. The smoothing preserves any gauge covariance of $c$ since the link Laplacians with Wilson drift commute with gauge rotations.

## 2. The two Hessian bounds

Let $K$ denote the Ricci tensor plus the Wilson Hessian in the free variables, and $\Omega$ the diagonal matrix of $\omega_k$. The diagonal block satisfies $K_{kk}\preceq(6\beta+2)\mathrm{Id}$. Indeed the spherical Hessian of a negative linear function is the corresponding positive linear function times the metric, and Ricci is 2. The distinct blocks vanish off common faces and are bounded by $\beta$ per cofacial pair by quaternion isometry.

On the support of $\chi$, every face touching a free link has chord at most $2\delta$. In parallel frames around a face the Hessian divided by $\beta$ differs by $O(\delta)$ in operator norm from the positive square of the sum of the four oriented variations. To see this follow the four factors in cyclic order, expressing each infinitesimal insertion in the initial frame by conjugation, reversing signs and transporting for inverse traversals. The diagonal term is $\operatorname{Re}P$ times each squared norm. The mixed entries are $-\operatorname{Re}(u_j u_k P)$ in traversal order. Replacing $P$ by 1 costs at most its chord times the product of norms. Use zero on pins. Each link belongs to six faces. Hence $K\succeq-C\beta\delta$.

The weight comparison is also local. For cofacial neighbors,
$$
    |b_k-b_j|\le C m^{-1/2}\min(b_k,b_j) .
$$
In fact the radial function $b(r)=1+r^2/(\sqrt{m^2+r^2}+m)$ has logarithmic derivative bounded by $C/\sqrt m$. For $r\le m$ use $b'(r)\le r/m$ and $b(r)\ge1+r^2/(3m)$, and for $r\ge m$ use $b(r)\ge r/3$. Since
$(\omega_k+\omega_j)/2-b_k b_j=(b_k-b_j)^2/2$,
the error from replacing the symmetric part of $\Omega K$ by $\Omega^{1/2}K\Omega^{1/2}$ costs at most $C\beta/m$ times the weighted squared norm by the bounded degree. Thus on the support,
$$
          \langle\Omega v,Kv\rangle\ge
                    -C\beta(\delta+m^{-1})\sum_k\omega_k|v_k|^2 .    \tag{2}
$$

## 3. Testing with a cutoff inside the divergence

Use $v=D f$, $T_k=D_k^*(\chi^2 v_k)$, $T_\omega=\sum_k\omega_k T_k$ and
$$
 G=\mathbb E\chi^2\sum_k\omega_k |v_k|^2,\qquad
 Y=\mathbb E\chi^2\sum_{k,j}\omega_k |D_j v_k|^2,\qquad
 J=\mathbb E |D\chi|^2\sum_k\omega_k |v_k|^2 .
$$
All free derivatives are covariant. Conditional centering gives $Q_k T_k=T_k$. Expand $\sum_k\omega_k\|t Q_k c-T_k\|^2\ge0$. Since $tc=tf+Lf$,
$$
              t^2 A\ge 2tG+2\langle Lf,T_\omega\rangle
                                       -\sum_k\omega_k\|T_k\|^2 .   \tag{3}
$$
The product-manifold commutation formula is $D L f=D^* D v+K v$ for the weighted rough Laplacian on one-forms. It follows by commuting the ordinary Laplacian with the gradient (Ricci term), then differentiating the drift (action Hessian). Integrate the rough Laplacian once and use (2). For any fixed $0<\epsilon<1/3$,
$$
     \langle Lf,T_\omega\rangle
       \ge(1-\epsilon)Y-C_\epsilon J-C\beta(\delta+m^{-1})G .
$$
The cutoff derivative term is bounded by $2\sqrt{YJ}$.

For any link vector field $z$ the weighted divergence square in that coordinate equals the integral of $\operatorname{tr}[(D_k z)^2]+\langle z,K_{kk}z\rangle$. This follows by integrating by parts and interchanging the two covariant derivatives, or by polarization of the commutation calculation retaining the transposed derivative indices. The trace is at most the squared Frobenius norm, even when $z$ is not a gradient. Apply this to $z=\chi^2 v_k$ and use $\chi^4\le\chi^2$:
$$
       \sum_k\omega_k\|T_k\|^2
                  \le (1+\epsilon)Y+C_\epsilon J+(6\beta+2)G .
$$
The coefficient left on $Y$ in (3) is $1-3\epsilon>0$. Moreover choose $\chi$ as a fixed smooth function of the price sum divided by $\delta^2$. Since $|D_k S_p|^2\le2S_p$ and the derivatives are supported on incident links, $|D\chi|^2\le C/\delta^2$ on the transition layer and vanishes elsewhere. Consequently $J\le C_\delta l^2\beta A=o_\delta(\beta^2 A)$ by the first line of (1). Substituting in (3) gives (1). These calculations apply first on smooth functions, and then by approximation on each fixed compact product with its smooth positive law, using the resolvent in the free variables.

The cutoff is in the test field inside the divergence. This placement avoids estimating a large derivative of $f$ on a rare event merely from its probability.
