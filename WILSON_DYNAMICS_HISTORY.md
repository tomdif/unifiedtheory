# Shorter clocks from the reverse history on the actual cube

This is a conditional reduction of [the continuum report](wilson_swarm/results/continuum-20261231T211221959409Z.md), called R below. It keeps the original three spatial sides. For this geometry the entropy bound R (13) at \(T=H\) suffices on **every** level. The large-distance comparison R (16)–(19), the common-exterior argument of R (29), the gas normalization proposal R (42) and the reverse splice estimate S1 are unnecessary here.

## 1. Statement and inputs

Use the isotropic periodic Wilson cube of physical side \(P\), \(D=D_n\) fine ticks per unit and \(L=PD\). Keep the actual bare coefficient at this pair. Write \(Q\) for its positive all-sector transfer in Perron units on the spatial side \(L\) and
\[
   Y(t)=\log\operatorname{Tr}Q^t
\]
with \(t\) in ticks. Here \(Y\) is nonnegative and decreasing. Assume the following reverse sampling input on the **reference cube alone**.

* For high levels \(i\), the parent field \(U_{i-1}\) and a tape \(W_i\) indexed by coarse sites determine \(U_i\) within radius \(C H_i^C\) coarse ticks. A reference tape consists of independent uniforms. In the true history the conditional law of the recovered tape given the coarser history depends only on \(U_{i-1}\). Here \(H_i=B+\xi\log D_i\), and \(3\le D_i/D_{i-1}\le C H_i^C\).
* For any probability tilt of the true history with density at most \(e^M\), \(M\ge1\), the expected conditional divergence of \(W_i\) given the coarser history to product uniforms is at most \(C H_i^C M\).

These are the consequences needed from R §§6–7. Given R (13), disintegrate the simulation uniforms conditional on the generated raw groups, using the same disintegration under the true kernel. This preserves the raw divergence against the simulation kernel by the chain rule. A history tilt replacing the conditioning on the parent by the complete earlier history adds at most \(M\) to the averaged divergence, by comparison to the true reverse Markov chain. This construction needs a local decoder. It does not need local recovery in the other direction. I have **not** verified the nonlinear estimates yielding R (13).

The remaining density bound follows directly from R (3). If \(s<n\), any \(b\) specified links of \(U_s\) have joint density against product Haar at most \(\exp(C H_{s+1} b)\), by the independent last noise conditional on input and tags, followed by mixing. This also holds under a tilt that depends only on the finest field, since that tilt precedes the forward noise draws. At \(s=n\) the bare Wilson bound \(Y(t)\le C(1+\beta)L^3\) for \(t\ge1\) follows from the one-row kernel upper bound, the constant-function Rayleigh lower bound for its Perron value and monotonicity. We use \(\beta=O(1+\log D)\).

**Fixed period.** Allow constants and the starting level in the reverse input to depend on \(P\). For any fixed \(1\le r\le P/2\), on late meshes
\[
                  Y(2\lfloor rD/2\rfloor)\le C_{P,r}.              \tag{1}
\]
In particular this yields a bounded earlier trace for the actual transfer in the ordered mesh limit. No auxiliary rectangle is assigned its own history.

**Dependence on period.** A separate quantitative version assumes that for every fixed \(\eta>0\) the reverse input holds with constants independent of \(P\) once \(D_{i-1}\ge P^\eta\) and the level exceeds a fixed cutoff depending on \(\eta\). Then uniformly for \(1\le r\le P/2\), for every \(\varepsilon>0\),
\[
         Y(2\lfloor rD/2\rfloor)
                \le C_\varepsilon P^{3+\varepsilon}(1+P/r^2)^3.       \tag{2}
\]
The uniform input is stronger than R's fixed-period statement. No uniform conclusion is being drawn from unspecified \(C_P\).

## 2. Lifting a whole pair of cuts

Let \(a\) be an even tick clock, \(a\le L/2\). Choose an even decrement \(\Delta\ge 32\) with \(\Delta<a/4\), put \(a'=a-\Delta\), \(h=\Delta/D\), and take a strip of tick width \(a/2+\lfloor\Delta/4\rfloor\). Denote its laws at clocks \(a,L\) by \(\rho,\sigma\). Then
\[
       \rho(E)\le e^{Y(a')}\sigma(E)^c,\qquad
                         c\ge\Delta/(2L).                            \tag{3}
\]
Indeed start at \(t=a\), go to \(s=\min(2t-a',L)\), then repeat. For an indicator strip insertion \(J_E\) of width \(w\) the Hilbert–Schmidt square of \(J_E Q^{s/2-w}\) is bounded by \(e^{Y(s)}\Pr_s(E)\), by the ordinary reflected two-copy estimate. The other squared norm is \(e^{Y(2t-s)}\). Thus
\[
  \log\Pr_t(E)+Y(t)
    \le \tfrac12[\log\Pr_s(E)+Y(s)]+\tfrac12Y(a').
\]
The whole strip fits already on the first step since \(s\ge2w\). Telescope, using \(Y(L)\le Y(a')\) and the doubling of \(t-a'\), to obtain (3). In fact its exponent can be reduced from \(Y(a')\) to \(Y(a')-Y(a)\), since the terminal weighted term uses \(Y(L)\le Y(a')\).

Truncate \(d\rho/d\sigma\) at \(\exp((Y(a')+\log 2)/c)\) by discarding the higher values. Equation (3) retains \(p\ge1/2\) of \(\rho\). Lift the normalized retained law to the full original history by weighting its finest strip only. Its density bound is \(e^M\) with
\[
                  M\le C(P/h)(1+Y(a')).                              \tag{4}
\]
Every cut pair at offsets \(u,u+a/2\), \(0\le u\le\lfloor\Delta/4\rfloor\), has the law of a normalized submeasure of mass \(p\) of the ordinary opposite pair at clock \(a\). We need just **one** good choice of \(u\).

## 3. Average the tape cost at its own level

For any \(\eta>0\) sufficiently small, take a high starting denominator \(d=D_s\ge P^\eta\), \(s<n\). Use constants depending on \(P\) instead in the fixed-period version. For a cut at physical time \(v\), its tape reads at level \(i>s\) lie within physical distance
\[
          R_i\le C\sum_{k\ge i} H_k^C/D_{k-1}
               \le C_\eta D_{i-1}^{-1+\eta}
\]
of \(v\), by the block bounds and geometric growth. Include one coarse tick in this allowance. The corresponding starting-field reads use radius \(R_{s+1}\). Choose the minimum starting level high enough that the two starting-field strips are disjoint.

Fix a deterministic order of the tape sites, first by increasing level. For the tilted full history write \(d_{i,x}\) for the expected conditional divergence of the tape at \(x\) to its independent reference, given \(U_s\) and all preceding tape sites. By the input and the chain rule
\[
                  \sum_x d_{i,x}\le C H_i^C M.
\]
For any fixed \(u\) keep only the paired strips of reads in each tape. Their joint conditional divergence given \(U_s\) is at most the sum of the corresponding \(d_{i,x}\), since dropping preceding coordinates reduces expected divergence to a fixed reference. Further dropping the unused starting links cannot increase this conditional term either. For uniform \(u\) in the range of §2 each level-\(i\) site is used with probability at most \(C(R_i+1/D)/h\), including the two strips. Thus for some \(u\) the conditional tape cost is at most
\[
        C_\eta(M/h)\sum_{i>s}D_{i-1}^{-1+2\eta}
              \le C_\eta(M/h)d^{-1+2\eta}.                          \tag{5}
\]
In particular a cost growing as a power of \(\log D_i\) at each level is summable. Using the widest strip for all levels would lose this fact.

The starting strips use at most \(C_\eta P^3 d^{3+\eta}\) links. Their divergence to product Haar costs at most \(C_\eta P^3 d^{3+2\eta}\), using the last-noise bound **without** an added \(M\). Decode with these two sets of independent Haar links and independent tape coordinates. Their output law is a product because the two cones are disjoint. Data processing gives the same total divergence bound for the retained cut pair against this product.

For clarity, the ordinary opposite-cut density at clock \(a\) is \((Q^{a/2}(x,y))^2/e^{Y(a)}\). Its affinity with any product probability is at most \(e^{-Y(a)/2}\) by the operator norm, also for singular marginals by taking their absolutely continuous parts. A retained normalized submeasure of mass \(p\) with divergence \(K\) to that product gives affinity at least \(\sqrt p\,e^{-K/2}\) by Jensen. Combining with (4)–(5) proves
\[
       1+Y(a)\le C_\eta\left[
               P^3 d^{3+2\eta}+
                \frac{P}{h^2}(1+Y(a'))d^{-1+2\eta}\right].            \tag{6}
\]
The sharper version of (3) allows replacing \(1+Y(a')\) in (6) by \(1+Y(a')-Y(a)\). This is a one-clock comparison using full spatial cuts. There are no conditional extensions across spatial seams.

## 4. Closing the recurrence

Write \(U(a)=(1+Y(a))/P^3\). Take the least eligible level with
\[
          d\ge \max\{d_*,P^\eta,[(P/h^2)U(a')]^{1/4}\},
\]
where \(d_*\) ensures disjoint cones. The last block overshoots this threshold by at most a factor \(C_\eta d^\eta\), absorbable by a slightly increased exponent. If the requested level is unavailable or is the finest one, use the bare bound in §1, since \(D\) then obeys the same overshoot bound. Consequently for small \(\eta\) we have
\[
 U(a)\le C_\eta\left[P^{5\eta}+
        ((P/h^2)U(a'))^q\right],\qquad q=3/4+3\eta<1.                \tag{7}
\]
For fixed \(P\) allow a larger constant here.

Start at \(a=2\lfloor rD/2\rfloor\). At step \(j=0,1,\ldots\) take \(\Delta_j\) equal to \(rD\,2^{-j-4}\) rounded down to an even integer. For the first \(J=\lceil C\log\log(3+D)\rceil\) steps all decrements exceed 32 on late meshes, all clocks stay above \(rD/2\), and \(h_j\ge c r 2^{-j}\). Apply (7) to \(\log^+U\). The cost at step \(j\) is bounded above by
\[
        C_\eta+5\eta\log P+q\log(1+P/r^2)+Cj
\]
plus \(q\log^+U(a')\). The final term \(q^J O(1+\log D)\) tends to zero by the bare estimate for a sufficiently large absolute \(C\) and small \(\eta\). Summing the geometric series gives (1) and, with the uniform input, the bound
\[
  1+Y(a)\le C_\eta P^{3+5\eta/(1-q)}(1+P/r^2)^{q/(1-q)} .
\]
Let \(\eta\) be sufficiently small for the requested \(\varepsilon\), using \(1+P/r^2\le 2P\), to obtain (2).

## 5. What remains

The argument bypasses R §8 and the common-exterior issue of R §9 for the three original spatial sides. It does not prove R (1) on all shorter spatial rectangles. At each fixed retained \(P\), (1) bounds the full thermal entropy at clock \(L\) by \(2Y(L/2)\), by a convex secant. This removes mesh divergence at that fixed geometry if the one-step premise holds. Even (2) allows order \(P^{3+\varepsilon}\) thermal entropy. Neither this growth nor a fixed-period finite gap implies a uniform positive physical mass. The missing ingredients include a verified reverse-history estimate and an infrared bound strong enough to suppress the low spectrum as the physical side grows.
