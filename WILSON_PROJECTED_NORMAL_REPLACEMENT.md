# Gaussian replacement on a selected linear subspace

28 December 2026 (New York) · Proof for review · [Application](WILSON_LOG_PROJECTION_LAW.md)

## 1. A directional test for total variation

Write $\gamma_k$ for the standard Gaussian on $\mathbb R^k$. Use total variation norm $\|\mu-\nu\|_{\rm TV}=\sup_{|f|\le1}|\mu f-\nu f|$. In an orthogonal splitting write a vector as $(u,w)$ with $u\in\mathbb R^k$. Let $\mu$ have density proportional to $\mathbf 1_D e^{-V}$ with respect to Lebesgue measure on the full space, for a domain with interior and $V$ smooth there. Take a smooth cutoff $0\le\chi\le1$ supported inside the domain. Define
$$
     e=\mathbb E_\mu(1-\chi^2),\qquad
       r=\nabla V-(u,w).
$$
If $e\le1/2$, then
$$
   \boxed{\displaystyle
     \|\mu-\gamma_k\otimes\mu_w\|_{\rm TV}
          \le 4e+C\left(\mathbb E_\mu|\nabla_u\chi|^2+
                                \mathbb E_\mu|\chi r_u|^2\right)^{1/2}.} \tag{1}
$$
Here $\mu_w$ is the actual complementary marginal. Compact cutoff support suffices. A product with independent standard normal variables may use the same cutoff independent of the added variables, by a further radial cutoff and dominated convergence. Any subsequent orthogonal change of coordinates is allowed.

First replace $\mu$ by $\nu=\chi^2\mu/(1-e)$ at total variation cost at most $2e$. This also changes the complementary marginal by at most $2e$. For fixed complementary coordinate of positive density, write the conditional of $\nu$ as $g^2\,d\gamma_k$ with $g\ge0$. The conditional TV distance from $\gamma_k$ is bounded by
$$
      \int |g^2-1|\,d\gamma_k
         \le 2\sqrt{2(1-\gamma_k g)}
         \le 2\sqrt{2\operatorname{Var}_{\gamma_k}g}
         \le 2\sqrt{2\int|\nabla g|^2\,d\gamma_k}.
$$
The last step is Gaussian Poincaré, also obtained from [the convex variance bound](WILSON_CONVEX_QUADRATIC_SCORES.md) on increasing balls by integration to the limit. Integrate in the complementary marginal with Cauchy. The integral of the derivative squares is
$$
          (1-e)^{-1}\mathbb E_\mu
                           |\nabla_u\chi-\tfrac12\chi r_u|^2
$$
by differentiating the square root of the density relative to $\gamma_k$ at fixed $w$. This proves (1). It replaces the selected coordinates independently of the remaining ones, a stronger conclusion than a bound on the chosen marginal alone.

## 2. A small change in the selected coordinates

Suppose under $\mu$,
$$
 \begin{aligned}
     \|\mu-\gamma_k\otimes\mu_w\|_{\rm TV}&\le\eta,\qquad
                        \mathbb E_\mu|u|^2\le C_0 k,\\
       \mathbb E_\mu|F(u,w)|^2&\le C_0 k s^2,\qquad
    |F(u,w)-F(u',w)|\le s |u-u'|,\quad 0\le s\le1/2 ,
 \end{aligned}
$$
where the last bound holds on the whole selected coordinate space for every $w$, and $F$ takes values in $\mathbb R^k$. Then
$$
                 \|\mathcal L_\mu(u+F(u,w))-\gamma_k\|_{\rm TV}
                                 \le\eta+C(C_0)s\sqrt k .             \tag{2}
$$
Replace $u$ by an independent standard Gaussian $u'$ at cost $\eta$ in the law of the result by contraction. Coupling $u'$ independently to the original pair gives
$$
       \mathbb E|F(u',w)|^2
          \le 2\mathbb E|F(u,w)|^2+2s^2\mathbb E|u-u'|^2
                                                      \le C_1 k s^2.
$$
For fixed $w$ and a smooth shift write $T(x)=x+F(x,w)$. This is a diffeomorphism since $x=y-F(x,w)$ is a contraction for each $y$ and $1+\nabla F$ is invertible. Its Jacobian determinant is positive by interpolation from the identity. The relative entropy of the image of $\gamma_k$ with respect to $\gamma_k$ is
$$
   \mathbb E_{\gamma_k}\!
       \left[\tfrac12 |F|^2+\operatorname{tr}\nabla F-
                                      \log\det(1+\nabla F)\right].
$$
Use change of variables and Gaussian integration by parts for $x\cdot F$. The last two terms together have absolute value at most $C k s^2$ by the trace power series since $\|\nabla F\|_{\rm op}\le s\le1/2$. The total variation norm is at most twice the square root of relative entropy. Indeed for a probability density $p$ against a reference probability, $p\log p-p+1\ge(\sqrt p-1)^2$ and apply Cauchy to $p-1$. Average in $w$ to prove (2).

For Lipschitz $F$ mollify in $x$ alone. The Lipschitz bound persists and the squared shift converges in integral. Pass to the limit by testing bounded continuous functions, which suffice for the TV norm of finite Borel measures on Euclidean space by regularity. The estimate also applies to a shift initially defined on a closed convex region of the full vector whenever it is $s$-Lipschitz there in the full norm. Compose with Euclidean nearest point projection on that region to extend it. This projection is nonexpansive by the minimizing inequalities at two points.

