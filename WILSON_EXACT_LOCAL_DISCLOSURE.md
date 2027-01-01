# Exact preservation of a field law at bounded information cost

28 December 2026 · Argument for review · [Application to the Wilson pressure](WILSON_DISCLOSURE_PRESSURE.md) · [Earlier approximate code](WILSON_LOCAL_CUT_MESSAGES.md)

A small error in total variation does not, by itself, control mutual information on a fine lattice. Here is a way to obtain an **exact** stationary transition from a list of increasingly accurate local proposals. The resulting cost is an average relative entropy. This is enough to measure information through overlapping patches without taking a union bound over the patches.

## 1. A coupling lemma

Use standard Borel spaces. Let $\mu$ be a probability on configurations $x$, let $A$ be a record which must not change, and let $S,S'$ be old and new records. For each integer $j\ge1$ suppose a trial consists of

* $x\sim\mu$ and an independent tape $u$ with law $\lambda_j$,
* a proposed field $y$ and a message $m$ in an alphabet of size $K_j$.

The output must satisfy $A(y)=A(x)$ and
$$
              S'(y)=d_j(S(x),u,m) .
$$
The encoding step may see all of $x$. Write $\Gamma_j$ for the trial law of $(x,y)$. Assume, with constants common to the trials,
$$
 \begin{split}
   \log K_j&\le C(1+\log(j+1))^b,\\
   \|\Gamma_j-\Xi_j\|_{\rm TV}&\le\delta_j\le 1/[100(j+1)^2],
 \end{split}                                                        \tag{1}
$$
where TV for probabilities is the supremum over events. Each $\Xi_j$ is a symmetric probability with nonnegative quadratic form. For example, take a mixture of pairs conditionally independent and identically distributed given a common latent variable. The two marginals of $\Xi_j$ need not be exactly $\mu$. An estimate only on the output marginal of the trial does not give (1).

Then there is a joint law of $(x,y,J,u,m)$ with **both** field marginals $\mu$, symmetric field pair, and the same two pointwise conclusions at the selected index. For $W=(J,u,m)$ put
$$
      \pi(dj,du,dm)=\frac{1}{j(j+1)}\lambda_j(du)
                       \operatorname{Unif}_{K_j}(dm).
$$
We have, with a constant depending only on $C,b$,
$$
     D(\mathcal L(x,W)\Vert\mu\otimes\pi)\le C',\qquad
     I_\mu(A;S')\le I_\mu(A;S)+C'.                                \tag{2}
$$
The selected tape can depend on the input. The entropy charge includes this dependence. No assertion of a finite alphabet for the exact transition is needed.

## 2. Balancing the two marginals

Use the meet of finite measures, obtained by taking the smaller density against their sum. Put $B_j=\Gamma_j\wedge\Gamma_j^{\rm op}$. This is symmetric, its first marginal is at most $\mu$, and its missing mass is at most $2\delta_j$ by symmetry of $\Xi_j$. For any measurable $0\le a\le1$, with $r=\mu a$,
$$
         \int a(x)a(y)\,dB_j\ge r^2-5\delta_j .                    \tag{3}
$$
Indeed, changing from $B_j$ to $\Gamma_j$ costs at most $2\delta_j$ and from there to $\Xi_j$ at most $\delta_j$. Test the nonnegative form against $a-\Xi_{j,1}a$ to bound the last quadratic form below by $(\Xi_{j,1}a)^2$. Changing that marginal back costs at most $2\delta_j$.

Start with residual marginal $a_1\mu=\mu$. At stage $j$ take the submeasure
$$
       L_j(dx,dy)=a_j(x)a_j(y)B_j(dx,dy),\qquad
       a_{j+1}\mu=a_j\mu-(L_j)_1 .
$$
This leaves $0\le a_{j+1}\le a_j$ since $(B_j)_1\le\mu$. Both residual marginals are identical. With $r_j=\mu a_j$,
$$
       0\le r_{j+1}\le r_j-r_j^2+5\delta_j,\qquad
                         r_j\le 2/j .                             \tag{4}
$$
For $j\le2$ the last bound is automatic. For $j=2,3$ the next bound follows from $r-r^2\le1/4$. For $j\ge4$ the quadratic is increasing on $[0,2/j]$, and $2/j-4/j^2+1/(20j^2)\le2/(j+1)$. Thus $\sum_jL_j$ is an exact symmetric coupling of $\mu$ with itself.

Lift each $L_j$ to the trial including $u,m$ by multiplying by $dL_j/d\Gamma_j$ on the two fields. Give it label $J=j$. All pointwise identities survive. This constructs the joint law by summing submeasures. It does not assume that repeatedly running an approximately stationary kernel on a biased remainder preserves its error estimate.

## 3. Charging the attempt index and tape

For each $j,m$, the selected marginal on $x,u$ at these labels is at most $\mu(dx)\lambda_j(du)$. This follows from submeasure domination before disintegrating any selected law. Consequently the likelihood against $\mu\otimes\pi$ is bounded above by $j(j+1)K_j$ on this piece. Also $\Pr(J\ge j)=r_j$. Hence
$$
 \begin{split}
 D(\mathcal L(x,W)\Vert\mu\otimes\pi)
       &\le \mathbb E[\log(J(J+1))+\log K_J]\\
       &\le C_1\sum_{k\ge0}2^{1-k}(1+k)^{1+b}<\infty .
 \end{split}
$$
Take $b\ge0$ without loss. The second line groups $2^k\le J<2^{k+1}$. By the chain rule the left hand side dominates $I(x;W)$, which dominates $I(A(x);W\mid S(x))$. Using the decoder and the unchanged record,
$$
  I_\mu(A;S')=I(A(y);S'(y))\le I(A(x);S(x),W)
                            \le I_\mu(A;S)+C' .
$$
This also proves the same incremental estimate conditional on an additional unchanged record $Z$, by using $I(x;W)\ge I(A(x);W\mid S(x),Z(x))$. The full initial law in (1) is still the ordinary law. One need not bound the trials on individual fibers of $Z$.

In fact the positive log likelihood in the first part of (2) has a uniformly bounded moment of every fixed order, by the same dyadic sum. There is no uniform worst-case length conclusion. In the [finite checks](scripts/wilson_disclosure_checks.py) the trial and its transpose have different marginals and are trimmed before any estimate on the residual. The [Lean checks](UnifiedTheory/Audit/WilsonDisclosureEstimates.lean) cover selected scalar steps. The measure-theoretic argument is given above.

