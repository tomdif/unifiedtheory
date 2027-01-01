# A cubic short-trace allowance on one square cross section

23 December 2026 AST · Conditional proof for review · [Root comparison](WILSON_ROOT_BAND.md) · [Preceding criterion](WILSON_QUARTER_GAP.md) · [Thermal estimate](WILSON_BULK_TRACE.md)

## 1. Criterion

Keep all the hypotheses, definitions and units of the preceding criterion. In particular $\gamma$ is the gap including all electric sectors, with repeated vacuum counted as zero. Write
$$
 P=1+Y(r/8;r,r,r),\qquad
 B=C_B(1+P/Q)[1+\log(1+P/Q)],\qquad Q\ge Q_* .
$$
For absolute $c_*,c>0$ and sufficiently large numerical $C_B,Q_*$, the conditions
$$
 \boxed{\displaystyle
   P\le c_* Q^3,\qquad
   r\gamma(r,r,sr)\ge Q\quad(1/4\le s\le11B)}                      \tag{1}
$$
suffice for a short trace on a larger cube and a uniform gap on the larger spatial rectangles. More precisely with $t=1+2P/Q$,
$$
 \begin{split}
 U(rt;2rt,2rt,2rt)&\le e^{-cQ},\\
 \gamma(X)&\ge cQ/(4rt)\qquad(\min_i X_i\ge2rt).
 \end{split}                                                        \tag{2}
$$
The second conclusion also holds at the original cutoffs of the extraction, for all sufficiently fine meshes, after rounding the starting clock and taking twice that rounded value as the starting side.

In particular at one sufficiently large $r$ it suffices that
$$
         \gamma(r,r,sr)\ge K r^{-1/3}\qquad
            (1/4\le s\le K r^{4/3}(1+\log r)) ,                    \tag{3}
$$
with $K$ depending only on the reference pressure data. A fixed lower bound in physical units on the same family of boxes is stronger than needed. Even a successful one-scale test can give a very small final constant. The finite interval in $s$ becomes longer as the allowed gap becomes smaller.

## 2. Proof

Take units of $r$ as in §2 of the preceding criterion. Its large-aspect argument depends on the choice of $B$ and the gap in (1), independently of the power allowed for $P$. In those units,
$$
 \begin{gathered}
 h(s)=s[p_3(1,1,s)-p_2(1,1)],\quad h(1/8)\le2P,\\
 0\le s h(s)\le e^{-Qs/4}\quad(B\le s\le3B).
 \end{gathered}
$$
If $h(1/4)>\epsilon Q$, use the sufficiently small fixed $\epsilon$ of [the root comparison](WILSON_ROOT_BAND.md) and take $s_0\in[1/4,B]$ with $h(s_0)=\epsilon Q$. Put
$$
 H(x)=h(s_0+x/Q)/Q,\qquad A=Q/8,\qquad T=QB,\qquad
 M=1+H(-A)/A\le1+16P/Q^2.
$$
We have the normalized unit gap up to $10T$ and $H\le e^{-T/4}$ on $[T,2T]$. Since $T\ge Q$ and $M\le1+16c_* Q$, all lower size requirements in the root comparison hold for large $Q_*$. Its conclusion gives
$$
       Q/8\le C_* M,\qquad 1/8\le C_*(1/Q+16c_*).
$$
Taking $c_*$ sufficiently small and then $Q_*$ sufficiently large excludes this. Thus $h(1/4)\le\epsilon Q$.

The rest is §2.3 of the [preceding criterion](WILSON_QUARTER_GAP.md). The vacuum tail from $1/4$ gives $h(1/2)\le C Q e^{-c_1 Q}$. The pressure comparison using (A76) gives $p_3(1,1,1)\le (32/9) h(1/2)$. At clock $t$ the unit cube has $U\le e^{-Qt/2}$. Growing the sides to $2t$ costs at most $8t^4p_3(1,1,1)$ in the absolute log-partition estimate, including restoration of the initial vacuum term. Since $t\le1+2c_*Q^2$, the error is still exponentially small in $Q$. This gives the first part of (2), and the dyadic growth of all three sides followed by clock doubling gives the second part and the asserted original-mesh estimate.

Finally $P\le1+(35/4)C_0r^2$ by the thermal estimate. Choose $Q=K_0 r^{2/3}$ with $K_0$ sufficiently large depending on $C_0$. Now $P\le c_*Q^3$ and $11B\le C' r^{4/3}(1+\log r)$. Taking $K\ge\max(K_0,C')$ in (3) proves the implication. No preliminary hypothesis on the limiting coefficient $D_\infty$ enters.

## 3. What failure would imply

On any extracted table with no uniform gap above some spatial size, (3) must fail at every sufficiently large $r$. More generally if the uniform original-lattice conclusion in §4 of [the terminal test](WILSON_SYM27_TERMINAL_TEST.md) fails, there is **one** extracted table with such a violating rectangle at every sufficiently large $r$. Take a sequence with all spatial lengths tending to infinity in physical units and first gaps tending to zero, and extract once. A successful test on the table at even one scale supplies the first line of (2), hence a strictly positive uniform lower bound on that sequence after rounding, a contradiction.

This argument does not provide the dynamical lower bound (3). In particular the small-volume eigenvalue asymptotics, a finite bare-coupling spin-foam expansion and the angular-model calculation concern other regimes. A continuum field construction and the passage to its physical spectrum require their own estimates.
