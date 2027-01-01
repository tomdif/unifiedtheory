# Persistence of a binary decision on an ordinary Wilson circle

28 December 2026 · Finite transfer result · [Finite list of decisions](WILSON_BRIDGE_SIGN_TESTS.md) · [Invariant tests](WILSON_SPARSE_INVARIANT_RETURN.md)

## 1. A rate without Perron vectors in the measurement

Take a finite periodic spatial Wilson lattice and a clock step of $\tau$ scaled units, an integer number of ticks. Let $K$ be the corresponding ordinary symmetric transfer divided by its top eigenvalue, with strictly positive kernel and nonnegative spectrum. Write $z_j=\operatorname{Tr}K^j$. Let $\mathcal I$ be the physical subspace fixed by all spatial translations, center flips, coordinate site reflections and the exchange of the two short axes. Call $q$ the second eigenvalue on $\mathcal I$ including multiplicity, taking zero for absence. All event sets below are gauge invariant and fixed by these same symmetries.

For a set $A$ of spatial cuts use the probability on a single **ordinary periodic** ring
$$
       p_j(A)=\Pr_{j\tau}\{X_{i\tau}\in A\text{ for all }0\le i<j\}.
$$
Both the set and the spatial shape are held fixed when changing $j$. Assume $z_l\le e^a$ for some $a\ge0$ and integer $l\ge 1$. Take $m>l$. Define two statistics
$$
       b(A)=p_m(A)^{1/m},\qquad c(A)=p_{m+1}(A)/p_m(A),
$$
with ratio zero when the denominator vanishes. For $d=b$ or $c$ put $D_d=\sup_A \min(d(A),d(A^c))$. Then
$$
 \boxed{\begin{aligned}
    q e^{-a/m}&\le D_b \le e^{a/m}[(1+q)/2]^{1-l/m},\\
    q^{m/(m-l)} e^{-a/(m-l)}&\le D_c\le e^{a/(m-l)}(1+q)/2 .
 \end{aligned}}                                                     \tag{1}
$$
The two ratios in $D_c$ are ratios of probabilities on **different periods**. They need not be below one. Only positive integrals enter either statistic.

## 2. Compression to a set

Put $K_A=\mathbf1_A K\mathbf1_A$ and $\kappa_A=\|K_A\|$. The path integral gives
$$
       p_j(A)=\operatorname{Tr}K_A^j/z_j,\qquad
       \kappa_A^j\le\operatorname{Tr}K_A^j
                      \le\kappa_A^{j-l}z_l\quad(j>l).
$$
Use the eigenvalue min-max inequality for compression for the last bound. If $A$ has positive Haar measure then the maximum on $A$ is attained on a nonnegative invariant unit vector. Indeed taking the absolute value only increases the quadratic form. A nonnegative maximizing eigenvector has nonzero average under gauge and spatial symmetries, still a maximizing eigenvector. Thus with $\psi$ the unit positive Perron vector,
$$
       \kappa_A\le q+(1-q)\int_A\psi^2,\qquad
             \min(\kappa_A,\kappa_{A^c})\le(1+q)/2.                 \tag{2}
$$
No domination of a moving eigenfunction by an invariant function of the same mean is needed.

Conversely for $q>0$ take a real unit eigenfunction $f$ of $q$ and its positive and negative parts $f_\pm$. Both have nonzero norm by orthogonality to $\psi$. With $A=\{f>0\}$, positivity of the kernel gives
$$
         \langle f_\pm,K f_\pm\rangle
            =q\|f_\pm\|^2+\langle f_+,K f_-\rangle
            \ge q\|f_\pm\|^2 .
$$
So **both** compressions have norm at least $q$. Any zero set may be assigned to either side.

The bounds for $b(A)$ follow at once. For $c(A)$ use log convexity of each trace power sequence. For $r_j=\operatorname{Tr}K_A^j$, $\kappa_A>0$,
$$
      \kappa_A\ge r_{m+1}/r_m\ge(r_m/r_l)^{1/(m-l)}
                    \ge\kappa_A^{m/(m-l)}e^{-a/(m-l)} .
$$
For $z_{m+1}/z_m$ use the same estimate with top 1. Dividing gives (1). In particular the lower estimate for a particular split needs only a Rayleigh quotient in each half. These bounds remain valid with multiple near-vacuum states and arbitrarily small stationary probabilities of the halves.

## 3. Physical choices and a finite tolerance

Use the compatible meshes in [the invariant criterion](WILSON_INVARIANT_CLUSTER_CRITERION.md) and any tested spatial aspect $s\ge1/4$. Let $Q\ge16$ and use
$$
 \begin{split}
 \tau&=1/(16\lceil Q\rceil),\quad
 l=\lceil(1+\sqrt{sP/Q})/\tau\rceil,\qquad v=l\tau,\\
 a&=5+2P+P\log(1+s)+sP/(4v),\qquad
 m=\lceil256(l+a)\rceil . 
 \end{split}                                                        \tag{3}
$$
One can use any provided upper bound for $P$ in this choice. Then $z_l\le e^a$ on fine meshes. For $1\le s\le v$ use the square estimate at $s$. For $s>v$ exchange $s,v$ and use $h(v)\le P/(4v)$. For $1/4\le s<1$ use $Y(v;1,1,s)\le D(s,1)=s h(1)+Y(s;1,1,1)\le 5P/4$. The additive slack covers passage to fine meshes at these fixed ratios.

Two useful thresholds at each such mesh are as follows.

* If the scaled invariant energy is $\le Q$, then $q\ge e^{-1/16}\ge15/16$ and both suprema in (1) exceed $0.92$.
* If that energy is $\ge16Q$, then $q\le e^{-16/17}<0.4$, and both suprema are $<0.72$.

Indeed $a/(m-l)\le1/255$, $m/(m-l)\le256/255$ and $l/m\le1/256$. For example the upper bound for $b$ at $q\le0.4$ is at most $0.7\exp((1+\log(10/7))/256)<0.72$. The other bounds follow from (1). Consequently at a tested length it would suffice to prove $\limsup D_b$ or $\limsup D_c$ at most $0.92$. The [finite list argument](WILSON_BRIDGE_SIGN_TESTS.md) allows a narrower test with a different tolerance.

The period in (3) is $O(1+\sqrt{sP/Q}+(P/Q)(1+\log(1+s)))$ in width units. Even though the thresholds are constants, the probabilities compared may be exponentially small in $m$. No statistical efficiency or Wilson persistence bound follows from the reduction alone.

