# A localized Poisson estimate for the covariance of two distant readings

24 December 2026 AST · Proof for review · [Wilson seam application](WILSON_SEAM_POISSON.md) · [Earlier contour estimate](WILSON_VERTICAL_HODGE.md)

## 1. The estimate

On a finite product of compact connected Riemannian manifolds without boundary take smooth strictly positive probability density proportional to $e^{-S}$. Write $L=d^*d$ for the nonnegative scalar diffusion with the weighted adjoint. Give the factors positions $r_i\in[0,D]$. Only the mixed Hessian blocks $M_{ij}=(\operatorname{Hess} S)_{ij}$ with $i\ne j$ enter the cost. Assume
$$
 \Delta_{ij}=|r_i-r_j|\le1\quad\text{if }M_{ij}\ne0,\qquad
 \sup_i\sum_{j\ne i}\Delta_{ij}^2\|M_{ij}\|_\infty\le J,\quad J>0 .        \tag{1}
$$
Let $F,G$ be real centered $L^2$ readings of the factors at positions $0,D$ respectively. Write $X=F+G$. For any $m\ge0$ with $R=D-2m>2$, take
$$
       H=R^2-4,\qquad q=(3^m-1)/4,\qquad \eta\ge0,\qquad U=(\eta+L)^{-1}X .
$$
At zero shift take the mean-zero solution. Put $c=\eta/2+4J/H$. Then
$$
 \boxed{\displaystyle
      \sqrt{\langle F,G\rangle_+}
        \le c\|U\|_2+
            \frac{\eta+4J/H}{c}\,\frac{e^{-2q}}{4H}\|X\|_2 .}           \tag{2}
$$
Here $x_+=\max(x,0)$. The estimate uses only the **sum** of the two readings. For example if $\eta=8J/H$, any trial function $f$ in the domain of $L$ gives
$$
 \boxed{\displaystyle
    \sqrt{\langle F,G\rangle_+}\le
                 \frac{8J}{H}\|f\|_2+
       \|X-(\eta+L)f\|_2+\frac{3e^{-2q}}{8H}\|X\|_2 .}                 \tag{3}
$$
The last term contains the norm of the original reading at doubly exponentially small cost in the buffer $m$. There is no assumption on the rest of the spectrum, no contour integral, and no bound on same-position Hessians in (1). In particular one may include an effective interaction of arbitrary range within one end.

We give a proof by two spatial localizations. The first uses the unknown covariance itself as a test with coefficient one. The second estimates the gradient of a shifted Poisson solution away from the supports. Using only the first localization with a linear cutoff would give one inverse power of the scalar generator at zero shift. The second gives two, and a corresponding gain of two powers of distance in the covariance estimate.

## 2. Splitting the source

First take smooth $F,G$. Use the weighted one-form Laplacian $A=dd^*+d^*d$, hence $A\ge dd^*$ and $Ad=dL$. Its off-diagonal blocks are the mixed Hessians, by the product formula in [the scalar proof](WILSON_VERTICAL_HODGE.md#2-a-resolvent-estimate-on-one-vertical-line). Put $v=dU$, so
$$
                    (A+\eta)v=dX,\qquad d^*v=X-\eta U .
$$
All vectors used below lie in the relevant domains by elliptic regularity on the finite compact product. Write $a$ for a block diagonal weight with constant real components $a_i$ on the one-form factors. For another positive weight $h$, suppose on all coupled pairs
$$
              |a_i-a_j|\le K\Delta_{ij}\sqrt{h_i h_j}.
$$
Expanding the quadratic form, the diagonal parts commute with these constant weights. Symmetry of the mixed blocks gives
$$
 \begin{split}
 \langle av,(A+\eta)av\rangle
 &=\langle a^2v,dX\rangle
        -\tfrac12\sum_{i\ne j}(a_i-a_j)^2
                          \langle v_i,M_{ij}v_j\rangle\\
 &\le \langle a^2v,dX\rangle+
                              \tfrac12 K^2 J\|hv\|^2 .              \tag{4}
 \end{split}
$$
For the last line use $2h_i h_j\|v_i\|\|v_j\|\le h_i^2\|v_i\|^2+h_j^2\|v_j\|^2$ and (1). The inner products here include integration.

Choose $W$ equal to one at the support of $dF$ and zero at the support of $dG$. Section 3 constructs $0\le W\le1$ and $h>0$ such that on coupled pairs
$$
 \begin{split}
 |W_i-W_j|&\le (4/H)\Delta_{ij}\sqrt{h_i h_j},\\
 |h_i^2-h_j^2|&\le 2\Delta_{ij}\sqrt{h_i h_j},\\
 W_i(1-W_i)&\le 2h_i^2/H,\qquad
               h_i=\epsilon=\tfrac12e^{-q}\quad(r_i=0,D).
 \end{split}                                                        \tag{5}
$$
In (4) with $a=W$, the source term is $\langle d^*v,F\rangle$. Set $Y=d^*Wv$. Since $W dF=dF$,
$$
 \langle Y,F\rangle=\langle d^*v,F\rangle,\qquad
 \langle Y,U\rangle=\langle Wv,v\rangle .
$$
Using $A\ge dd^*$ in (4) gives
$$
       \|Y\|^2+\eta\|Wv\|^2
        \le\langle d^*v,F\rangle+\frac{8J}{H^2}\|hv\|^2 .
$$
Bound the first square below by $2\langle Y,F-\eta U/2\rangle-\|F-\eta U/2\|^2$. The mixed term $\eta\langle F,U\rangle$ from the square cancels the one in $\langle d^*v,F\rangle$. This leaves
$$
 \begin{split}
 C:=\langle F,G\rangle
     &\le \tfrac14\eta^2\|U\|^2+
               \eta\langle v,(W-W^2)v\rangle+\frac{8J}{H^2}\|hv\|^2\\
     &\le \tfrac14\eta^2\|U\|^2+
                (2\eta/H+8J/H^2)\|hv\|^2 .                          \tag{6}
 \end{split}
$$

Now in (4) take $a=h^2$. Both source supports have the same $h$. Since $\langle X,U\rangle\ge0$, we obtain
$$
      \|d^*h^2 v\|^2\le\epsilon^4\langle X-\eta U,X\rangle+
                          2J\|hv\|^2
                   \le\epsilon^4\|X\|^2+2J\|hv\|^2.
$$
Write $Z=\|hv\|^2$, $u=\|U\|$. The identity $Z=\langle d^*h^2v,U\rangle$ yields
$$
       Z^2\le u^2(\epsilon^4\|X\|^2+2J Z),
        \qquad Z\le 2J u^2+\epsilon^2 u\|X\| .                       \tag{7}
$$
For the second inequality solve the quadratic or split according to the sign of $Z-2Ju^2$. Substituting in (6) gives
$$
        C\le c^2 u^2+(2\eta/H+8J/H^2)\epsilon^2 u\|X\| .
$$
Completing the square gives (2). Since $L\ge0$ one has $\eta\|U\|\le\eta\|f\|+\|X-(\eta+L)f\|$ for positive $\eta$, proving (3). Approximate general readings by smooth centered functions on their respective factors. The resolvent is bounded on the mean-zero space, also at zero shift for the fixed connected compact system. This extends the estimate to the stated readings.


## 3. Cutoffs, including half steps

Write $t(r)=\min(r,D-r)-m$ and $\rho=t_+$. Thus the inner interval is $[m,D-m]$ of length $R$. Set
$$
 h(r)=
 \begin{cases}
    \sqrt{1/4+t(r)^2}, & t(r)\ge0,\\
    \tfrac12\exp[-(3^{-t(r)}-1)/4], & t(r)<0,
 \end{cases}
 \qquad
 W(r)=1-\frac4H\int_0^r \min\{\rho(s),R/2-1\}\,ds .
$$
The triangle of area $R^2/4$ loses one unit of area at the top. This gives the endpoint values and $W(D-r)=1-W(r)$. On the left half $1-W\le 2\rho^2/H$, by integrating the unclipped triangle, and the right half follows by reflection. This proves the last line of (5).

For a pair of positions at distance $\Delta\le1$ with both inside, write $x,y$ for the two values of $\rho$. We have
$$
             h_i h_j\ge xy+1/4\ge (x+y)^2/4,
$$
the first inequality by Cauchy and the second by $|x-y|\le1$. This proves the bound for $h^2$ in (5). The integral between the positions is at most $\Delta(x+y)/2$. On each linear side this follows by dropping the clip. If the segment crosses the middle, both endpoints have $\rho\ge R/2-1$ and the integrand is constant. This proves the bound for $W$.

For a pair straddling one inner boundary put $t_i=-u,t_j=v$ with $u,v\ge0$, $u+v=\Delta\le1$. Write $h_i=e^{-z}/2$, $z=(3^u-1)/4\le u/2$ by convexity on $[0,1]$. Then
$$
 \begin{split}
     h_j^2-h_i^2
       &\le v^2+u/2\le (v+u)\max(1-u,1/2)\\
       &\le (v+u)e^{-u/2}\le 2\Delta\sqrt{h_i h_j}.
 \end{split}
$$
The integral defining the difference of $W$ is at most $v^2/2$, giving the other inequality by the same estimate.

If both positions are outside, they are on the same side, so $W$ is constant there. Write $a=3^{-t_{\rm inner}}/4\ge1/4$ at the nearer position, $h_{\rm inner}=e^{1/4-a}/2$ and $h_{\rm outer}=h_{\rm inner}e^{-z}$ for $z=a(3^\Delta-1)\le 2a\Delta$. Thus
$$
  \frac{|h_i^2-h_j^2|}{\sqrt{h_i h_j}}
        =h_{\rm inner}e^{z/2}(1-e^{-2z})
        \le \tfrac12 e^{1/4-(1-\Delta)a}\min(1,4a\Delta).
$$
For $\Delta\ge1/2$ the bound is at most $e^{1/4}/2<1$. For $\Delta\le1/2$ it is at most $4e^{-3/4}\Delta<2\Delta$ by maximizing $a e^{-a/2}$. This proves all of (5) for arbitrary real positions. In the Wilson applications a buffer of just four ticks has $e^{-2q}=e^{-40}$.

## 4. A time integral and a converse test

With $\eta=8J/H$ let $B=\eta(\eta+L)^{-1}$. Then
$$
 \|BX\|^2=\int_0^\infty t e^{-t}
                       \langle X,e^{-tL/\eta}X\rangle\,dt .           \tag{8}
$$
This follows by the scalar Laplace integral. Dropping the part after $T$ and adding $(1+T)e^{-T}\|X\|^2$ gives an upper bound. No limiting rate of the diffusion is used. Equivalently
$$
 \|BX\|=\inf_{f\in\operatorname{Dom} L}
                 \{\eta\|f\|+\|X-(\eta+L)f\|\}.
$$
One direction follows by resolvent contraction and equality holds at $f=U$. Thus a covariance bounded below by a positive constant requires either a large time integral for the **particular sum** $X$ or a large endpoint cost in (2). Slow modes orthogonal to that sum have no effect.

The same argument gives an estimate at any positive $\eta$. The multiplier on the test norm $\|\eta(\eta+L)^{-1}X\|$ is then $1/2+4J/(\eta H)$. It approaches $1/2$ at large shifts, where the estimate tends to the elementary polarization bound. It is the $J/H$ scale that lets an extensive mean-square Poisson estimate in three spatial dimensions suffice in the [Wilson test](WILSON_SEAM_POISSON.md).


## 5. The same bound for conditional updates

A different generator gives a test with no Hessian bounds at all. Take a finite product of probability spaces and a density bounded above and below by positive constants. Sites may be blocks of original variables. Put $E_i=\mathbb E[\cdot\mid\text{all but }i]$, $Q_i=1-E_i$, and $L=\sum_i Q_i$. For each pair of sites not conditionally independent given the others take $\Delta_{ij}\le1$. Use
$$
        J\ge\max_i\sum_{j\ne i:\ i,j\ {\rm interacting}} \Delta_{ij}^2,\qquad J>0,
$$
where the listed pairs contain all the possibly dependent pairs. Then (2)–(3) and (8) hold for this heat-bath generator. The two-sided density assumption is for each finite model, with no need to control the ratios uniformly.

Indeed, recall the [link construction](WILSON_UNEQUAL_LINKS.md#2-a-local-inequality-with-four-different-coefficients). Work in the direct sum of the ranges of the $Q_i$ and set $df=(Q_i f)_i$. Let $P_{ij}$ project orthogonally onto $\operatorname{ran} Q_i\cap\operatorname{ran} Q_j$. Use $(Dv)_{ij}=P_{ij}(v_i-v_j)$ for unordered pairs in one chosen order. Then $Dd=0$, $A=dd^*+D^*D\ge dd^*$ and $Ad=dL$. The off-diagonal block on the $j$-th range is $Q_i-P_{ij}$, a contraction since $P_{ij}\le Q_i$. For a conditionally independent pair, $Q_i Q_j=Q_j Q_i=P_{ij}$ by conditioning on the exterior, so the block vanishes. If a reading omits a site then its corresponding differential component vanishes. This gives all the properties used in (4)–(7). To see that the inverse at zero exists on the centered space, compare each $\|Q_i f\|^2$ written as an infimum over functions omitting $i$ to its product-law value. The product variance is bounded by the sum of the latter by telescoping conditional means. The finite density bounds transfer the inequality, though the resulting constant may be arbitrarily poor.

For a nearest-neighbor circular chain, treating each whole slice as one site gives $J=2$ independently of its dimension or its interactions. Equal-position pairs never cost anything. One can also multiply the update rates by $a_i>0$ with $d_i=\sqrt{a_i}Q_i$, $(Dv)_{ij}=P_{ij}(\sqrt{a_j}v_i-\sqrt{a_i}v_j)$. Then $Dd=0$ again and each off-diagonal cost gets a factor $\sqrt{a_i a_j}$. These changes alter the Poisson equation in (2). They convey no automatic bound on its solution.

