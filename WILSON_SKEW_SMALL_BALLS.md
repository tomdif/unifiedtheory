# Small balls for rows of an antisymmetric function

28 December 2026 · Probability lemma for review · [Original rank bound](WILSON_SKEW_RANK.md) · [Conditional channel](WILSON_SKEW_CHANNEL_POWER.md)

## 1. A row cannot look like most of its neighbors

Let $\nu$ be a probability measure and $v(c,d)=-v(d,c)$ a measurable function with values in a separable real Hilbert space $H$, with $\|v(c,d)\|\le1$. One may use complex vectors by taking the real scalar product. Assume the underlying spaces are standard Borel. Write
$$
               F(c)=v(c,\cdot)\in\mathcal H=L^2(\nu;H).
$$
Take measurable representatives of these rows. For every measurable $J$ of mass $p>0$, set $m=p^{-1}\int_J F\,d\nu$. Then
$$
              \|m\|_{\mathcal H}^2\le1-p/2.                       \tag{1}
$$
Indeed take $C,D$ independent under the conditional law on $J$. On $J^2$ the orthogonal projections of $v(C,D)$ onto functions of $C$ and functions of $D$ are $-m(C)$ and $m(D)$. Both have mean zero by skew symmetry. They are orthogonal by independence, so $2\mathbb E\|m(D)\|^2\le\mathbb E\|v(C,D)\|^2\le1$. Outside $J$, $\|m(d)\|\le1$ almost everywhere. This proves (1) on the whole space, including atomic laws with the skew condition enforced on every atom of positive mass.

For any $h\in\mathcal H$, $\|h\|\le1$, apply (1) to $J=\{c:1-\langle h,F(c)\rangle\le z\}$. On a set of positive mass,
$$
                 1-z\le\langle h,m\rangle\le\sqrt{1-p/2}\le1-p/4 .
$$
Thus for all $z\ge0$,
$$
        \boxed{\displaystyle
          \nu\{c:1-\langle h,F(c)\rangle\le z\}\le4z .}            \tag{2}
$$
No smoothness, lower bound on a probability density, or finite dimension of the row space is assumed.

## 2. A positive kernel at each resolution

For $t>0$ put
$$
 G_t(c,d)=\exp\!\left(-\frac{1-\langle F(c),F(d)\rangle}{t}\right).
$$
As an operator on $L^2(\nu)$,
$$
              G_t\ge0,\qquad \operatorname{Tr}G_t\le1,\qquad
                     \|G_t\|_{\rm op}\le4t .                      \tag{3}
$$
For the first two, take the feature vector in the Hilbert direct sum of tensor powers
$$
       \xi(c)=e^{-1/(2t)}
           \bigoplus_{j\ge0}\frac{F(c)^{\otimes j}}{\sqrt{t^j j!}} ,
$$
including the scalar term. Its norm squared is $G_t(c,c)\le1$. The feature integral map $a\mapsto\int a(c)\xi(c)d\nu(c)$ is Hilbert–Schmidt with squared norm $\int G_t(c,c)d\nu(c)$ by Parseval. Its adjoint times itself is $G_t$. For the operator bound, the layer integral and (2) give
$$
 \int G_t(c,d)\,d\nu(d)
     \le\int_0^\infty 4z e^{-z/t}\frac{dz}{t}=4t
$$
for almost all $c$. Symmetry and the Schur bound suffice.

In particular if $C,C'$ are drawn independently given $A$, with common marginal $\nu$, and $K$ maps functions of $C$ to their conditional expectations given $A$, then
$$
  \operatorname{Tr}(G_t K^*K)
      =\mathbb E\|\mathbb E[\xi(C)\mid A]\|^2
      =\mathbb E G_t(C,C')
      \ \ge\ 1-\frac{1-\|K F\|^2}{t}.                            \tag{4}
$$
Here $\|K F\|^2$ integrates the squared Hilbert norm over $A$. Expand the features in an orthonormal basis for the trace identity. The inequality uses $e^{-x}\ge1-x$ and conditional independence. This identity uses two draws given the **same** input, distinct from the two independent input-output pairs in the [transmission estimate](WILSON_SKEW_CHANNEL_POWER.md).
