# Trace of the local cycle covariance for Wilson fluctuations

27 December 2026 · Proof for review · [Conditional Wilson box](WILSON_INTERIOR_GAUSSIAN_MODES.md) · [Adjoint energy](WILSON_COVARIANT_ENERGY_DENSITY.md)

## 1. The compressed covariance

Use $Q,\Omega,F,R,T,\Pi$ of [the interior mode calculation](WILSON_INTERIOR_GAUSSIAN_MODES.md). Thus $Q$ has $n=l^d$ vertices, $d=3$ or $4$, in the middle of a four-dimensional region, $R$ restricts to internal edges of $Q$, $\Pi$ is the ordinary orthogonal edge cycle projection of $Q$ and
$$
             C_l=\Pi R T^\dagger R^*\Pi,\qquad
             T=(d_1|_F)^*(d_1|_F).
$$
Write $g(p)_j=e^{ip_j}-1$, $\omega(p)=|g(p)|^2$, and use probability measure on momentum tori. Then
$$
               \lim_{l\to\infty}\frac1n\operatorname{Tr} C_l
                           =(d-1)G_4,\qquad G_4=\int\frac{dp}{\omega(p)}.
                                                                         \tag{1}
$$
More precisely for every $\epsilon>0$ there is $K<\infty$ independent of $l$ and a positive matrix $C\preceq C_l$ of norm at most $K$ such that $\operatorname{Tr} C/n\ge(d-1)G_4-\epsilon$ for every sufficiently large $l$. The same result holds with $C_l$ replaced by the restriction of the infinite transverse potential covariance to $Q$ followed by the two cycle projections.

## 2. Cutting off the inverse by a polynomial

In origin phases the infinite curl square $T_\infty=d_1^*d_1$ has symbol
$$
           \omega I_4-gg^*,\qquad 0\preceq T_\infty\preceq16I.
$$
This follows by expanding $\sum_{i<j}|g_i u_j-g_j u_i|^2$. Its compression to $F$ is $T$, since the zero extensions have curl supported on squares of $\Omega$. For a positive integer $k$ define the polynomial
$$
            F_k(t)=\frac{(1-(1-t/16)^k)^2}{t},\qquad F_k(0)=0 .
$$
It increases to $1/t$ on $0<t\le16$ and is at most $K_k<\infty$ on the whole interval. Thus
$$
 C^{(k)}=\Pi R F_k(T) R^*\Pi\preceq C_l,\qquad
                   0\preceq C^{(k)}\preceq K_k I .
$$
For fixed $k$ and sufficiently large $l$, between the edges of $Q$ the polynomial of the compression agrees exactly with the compression of $F_k(T_\infty)$. Indeed the maximum displacement in a power is bounded by a constant times its degree, and $Q$ is at distance at least $l-1$ from the omitted edges.

The restricted kernel on the first $d$ directions and the plane of $Q$ is a translation-invariant finite-range kernel before spatial truncation. Its symbol in those $d$ coordinates $p$ is
$$
          A_k(p)=\int F_k(\omega(p,q))
                   \left(I_d-\frac{g_d(p)g_d(p)^*}{\omega(p,q)}\right)dq ,
                                                                         \tag{2}
$$
where $q$ has $4-d$ components and $g_d(p)$ is the vector of the first $d$ differences. For $d=4$ omit the integral. Use the continuous extension at zero of the whole polynomial expression. Its norm is at most $K_k$.

## 3. Replacing the cycle projection by the periodic one in the trace

Periodize (2) on the $d$-torus of side $l$ using all $dn$ positive edges. The internal-edge compression differs from the open kernel on $Q$ only in rows within a fixed $k$-dependent distance from a seam. The error has rank $O_k(l^{d-1})$ and norm at most $2K_k$. Consequently after any orthogonal compression the trace changes by at most $O_k(l^{d-1})$.

The open cycle space, extended by zero on the missing wraparound edges, is a subspace of the periodic cycle space, of codimension $d l^{d-1}$. Indeed the incidence matrices have the same rank $n-1$ by connectedness. For the periodized kernel the trace on the two cycle spaces therefore differs by at most $K_k d l^{d-1}$. Now in each nonzero momentum fiber the periodic projection has range $g_d(p)^\perp$ of dimension $d-1$. On it (2) is scalar with value $\int F_k(\omega(p,q))\,dq$. The zero momentum has $d$ components and contributes at most $d K_k$. Riemann summation gives
$$
             \lim_{l\to\infty} \frac1n\operatorname{Tr} C^{(k)}
                           =(d-1)\int F_k(\omega(p))\,dp              \tag{3}
$$
with $p$ now four-dimensional. Send $k$ to infinity by monotone convergence. Near the origin $\omega(p)$ is comparable to $|p|^2$, so $G_4$ is finite. This proves the lower bound, including its bounded-norm version.

## 4. Upper bound and size of the discarded covariance

Let $C_l^\infty$ be the cycle-projected restriction of the infinite covariance with Fourier kernel $(I-gg^*/\omega)/\omega$. It is a finite matrix on $Q$ since each entry is an integral of an $L^1$ function. Then $C_l\preceq C_l^\infty$. To see this, extend a test in the range of $\Pi$ by zero on all other links to obtain $a$, a divergence-free array on the full lattice. In particular $R^*\Pi$ has image perpendicular to $\ker T$. The quadratic form of $C_l$ on this test is
$$
              \sup_{u\ {\rm supported\ in}\ F}
                        (2\langle a,u\rangle-\|d_1 u\|^2).
$$
On each frequency the projection of $\widehat u$ onto $g^\perp$ gives the whole pairing and its squared norm times $\omega$ is the curl cost. Completing the square bounds the integrand by $|\widehat a|^2/\omega$. Integration gives the claim. No bounded inverse of $T_\infty$ on the whole lattice is needed.

For $l$ large at fixed $k$, the already proved polynomial equality on $Q$ now yields
$$
   0\le \frac1n\operatorname{Tr}(C_l^\infty-C^{(k)})
        \le d\int(\omega^{-1}-F_k(\omega))\,dp ,
$$
since the integrand matrix difference is positive, the projection can be dropped for an upper trace bound, and there are at most $dn$ diagonal entries. This tends to zero as $k\to\infty$. With (3) it proves (1) and the infinite-covariance version.

## 5. Sharpness for an identity boundary

On the Gibbs box with identity boundary, take $b\to\infty$ at fixed $l$ and then $l\to\infty$. The [flat equality limit (2)](WILSON_PARALLEL_SUBSPACE.md#2-a-flat-background-and-a-gaussian-comparison) for $b\lambda_Q$ uses $C_l$. The eigenvalues $c_j$ of $C_l$ satisfy $\max_j c_j/n\to0$. In fact for fixed $k$, their maximum divided by $n$ is at most $K_k/n+\operatorname{Tr}(C_l-C^{(k)})/n$ for large $l$. The preceding estimate applies to the last term. It follows that $\sum_j c_j^2/n^2\to0$ by (1). The six directional tests in the projection proof now have means tending to $8(d-1)G_4$ and variance tending to zero. Polarization gives convergence in probability of the minimum to $8(d-1)G_4$ in the indicated iterated sense. Equivalently for each positive tolerance the limsup in $b$ of the probability of deviation by at least that tolerance tends to zero as $l\to\infty$. The constant in the conditional bound cannot be increased uniformly over its allowed boundary data.
