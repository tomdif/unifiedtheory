# A pressure tail bound from an isolated leading level

23 December 2026 AST · Research proof for review · [Local version](WILSON_ISOLATED_BRANCH.md) · [Companion determinant](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/swap_branch.md) · [Application to a square cross section](WILSON_SQUARE_GAP.md)

## 1. A uniform estimate

Take the real rectangular spectral representations and planar normalization of §1 of the local version. Denote the leading planar exponent by $h(s)$, nonnegative, convex and nonincreasing. The leading level is counted with multiplicity in defining its gap. Let $g>0$, $s_0$ in the interior of the domain, $gB\ge1$. Use the following assumptions:
$$
 \begin{gathered}
 h(s_0)\le\epsilon g,\qquad \epsilon=e^{-100},\qquad
       \gamma(s)\ge g\quad(s_0\le s\le s_0+10 B),\\
 h(s)\le g e^{-gB/4}\qquad(s_0+B\le s\le s_0+2B).
 \end{gathered}                                                     \tag{1}
$$
Here $s$ varies with the two spectator axes held fixed. Then for absolute $c>0,C<\infty$
$$
                h(s_0+y)\le C g e^{-c g y}
                                      \qquad(0\le y\le B).          \tag{2}
$$
In particular (2) does not lose an exponential depending on the heat trace or the spectator area. The second line of (1) remains essential. It can be obtained on a sufficiently long interval from much weaker trace bounds.

Write $T=gB$, $t=g(s-s_0)$ and $H(t)=h(s_0+t/g)/g$. We work on $0\le t\le10T$. If $H$ vanishes at any point of this interval then it vanishes on the interval to its right by monotonicity. For a zero before $10T$, simplicity implies real analyticity along the whole interval by the real simple-root argument for the determinant below, so the conclusion is immediate. We may suppose $H>0$ on $[0,T]$.

## 2. A sector that widens as the exponent decreases

Use the regularized determinant of (GBR1188–91) at auxiliary clock $1/g$, and complexify the variable $t$. Write $\lambda=1/w$ for reciprocal zeros. For real $t$ these are the exponentials of the planar exponents divided by $g$ in the exponent. On $\Re z>a$ they satisfy $|\lambda|\le e^{H(a)}$. Fix $a\in[0,T]$ and write $b=H(a)\le\epsilon$. Consider the function of the complex length
$$
 V(z)=\max\left(-1,\ \sup_\lambda
          \left[\log|\lambda|+\log\left|\frac{\lambda-1}{1+8b-\lambda}\right|\right]\right)
$$
where a logarithm of zero is $-\infty$. It is subharmonic. The finite-multiset argument in §3 of the local version applies to the logarithm of a modulus, with truncation below at $-1$. In particular all sufficiently small reciprocal zeros contribute below this truncation uniformly, and the pole lies outside the allowed disc.

Throughout the half-plane $V\le b$ since $\Re\lambda\le e^b\le1+2b$ makes the fraction have modulus at most one. On the real interval $[a,a+8T]$, the leading root is in $[1,1+2b]$ and its fraction has modulus at most $1/3$. All other roots have modulus at most $e^{b-1}$. Thus $V\le-1/2$ there. On the other hand, if any root satisfies $|\lambda-1|=\sqrt b$, then
$$
            V\ge\log(1-\sqrt b)-\log(1+8\sqrt b)\ge-10\sqrt b.
$$

In the upper quadrant based at $a$, at distance $r=|z-a|<4T$, the harmonic measure of $[a,a+8T]$ is at least
$$
                    \frac{4}{3\pi}\frac{\Re z-a}{r}.                \tag{3}
$$
Indeed square $z-a$ to map into the upper half-plane. The whole positive ray there has harmonic measure $1-2\arg(z-a)/\pi\ge 2(\Re z-a)/(\pi r)$. For $\zeta=(z-a)^2$, the tail beyond $64T^2$ has measure at most $\Im\zeta/(\pi(64T^2-|\zeta|))\le2(\Re z-a)/(3\pi r)$ by the Poisson integral. Conjugation handles the lower quadrant.

It follows that throughout
$$
                |z-a|<4T,\qquad \Re z-a>100\sqrt b\,|z-a|           \tag{4}
$$
we have $V<-10\sqrt b$. Indeed the upper bound is $b$ minus at least one half of (3). Hence no reciprocal root crosses $|\lambda-1|=\sqrt b$. On the real interval of (4) exactly one root is inside, counting multiplicity. The argument principle in $w$ on the image of the circle under inversion gives the same count everywhere in (4), which is connected. This one reciprocal root is holomorphic, and its principal logarithm extends $H$ with modulus at most $2\sqrt b$. These continuations agree wherever two sectors overlap, by the identity theorem. A vertical segment to the real axis stays in both sectors. This establishes (4) without summing any bound over levels.

## 3. Choosing the length from the real decay itself

Set
$$
       A=\max\left(1,\sup_{0<t\le T}
                        \frac{t}{1+\log(\epsilon/H(t))}\right).
$$
Then $1\le A\le T$ and $H(t)\le e\epsilon e^{-t/A}$ on $[0,T]$. We shall bound $A$ by a numerical constant. For $|z|<2T$, take $a=\Re z/2$ in (4). It follows that $H$ has a holomorphic extension bounded by one on the domain
$$
       |z|<2T,\qquad
       \Re z>200\sqrt{e\epsilon}\,|z|\exp[-\Re z/(4A)].              \tag{5}
$$
This is the useful consequence of keeping track of the angle in (4).

Let $W=T/A\ge1$ and use
$$
               z=A f(w),\qquad f(w)=w+0.01+8\log(1+0.001w).
$$
For $\Re w>0$ and $|w|<1.8 W$ this map lands inside (5). In fact integration along the straight segment bounds the log in modulus by $0.001|w|$, and
$$
 |f(w)|\le1.008|w|+0.01,\qquad
       \Re f(w)\ge0.01+8\log\max(1,0.001|w|).
$$
The first estimate gives $|z|<2T$. Together the estimates give $|f(w)|e^{-\Re f(w)/4}\le1100$, and $200\sqrt{e\epsilon}\cdot1100<0.01$. On the real slit $[1.2W,1.4W]$ the map goes into $[T,2T]$ by these same estimates and $f(w)\ge w$ there.

In the indicated right half-disc with that slit removed, the harmonic measure of the slit at real $0<x\le W$ is bounded below by $c_0 x/W$, for a numerical $c_0>0$. Indeed scale to $W=1$. The harmonic measure is positive inside by the maximum principle and has strictly positive inward derivative at the middle of the straight boundary by the boundary point lemma. The ratio to $x$ therefore has a positive minimum on the closed interval after extension at zero. Apply the subharmonic maximum principle to $\log|H(A f(w))|$, bounded above by zero and at most $-T/4$ on the slit. This yields
$$
                |H(A f(x))|\le e^{-c_0 A x/4}\qquad(0<x\le W).
$$
For $A/2\le t\le T$, the increasing real function $A f$ takes value $t$ at some $x$ with $t/(2A)\le x\le W$. Consequently $H(t)\le e^{-c_0 t/8}$ there.

In the definition of $A$, the terms with $t\le A/2$ are at most $A/2$. On the remaining interval the denominator is at least $\max(1,c_0 t/8-99)$, so the quotient is bounded by a numerical constant. Therefore $A\le\max(A/2,C_1)$ and hence $A\le C_1$. The earlier real bound $H(t)\le e\epsilon e^{-t/A}$ proves (2). This use of the unknown decay length avoids repeated continuation through discs of a fixed opening angle.

