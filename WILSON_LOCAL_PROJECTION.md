# Projecting a bounded lattice observation into the continuum field space

27 December 2026 (New York) · Conditional proof for review · [Quadrant core](WILSON_QUADRANT_CORE.md) · [Reflected grid error](WILSON_REFLECTED_GRID_ERROR.md) · [Application to one energy](WILSON_THRESHOLD_DENSITY.md)

## 1. Summary

Use the unselected OS space of [the quadrant proof](WILSON_QUADRANT_CORE.md). Work on the original isotropic periodic Wilson four-cubes of one ordered extraction (fine mesh first, then period). We use the following data of the [pinned specification](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Spec/Closed.lean):

* the unselected contour, word laws and generators in the quadrant proof,
* the ordered smeared limits for joint tests with strictly separated times, finite read cones shrinking in physical units and the cutoff reality and signed coordinate laws,
* the separated reflected bound of [the thermal proof](WILSON_THERMAL_HOLE.md) and, for §5 only, the generic point limits and the assumptions and estimates of [the grid proof](WILSON_REFLECTED_GRID_ERROR.md), including the one-factor comparison in companion M20–M26.

A finite read cone here only needs to fit within an arbitrarily small prescribed physical margin eventually. The same family, labels and subsequences must be used throughout. This is a deduction from the stated inputs. We have not rebuilt the upstream construction.

Use the physical coordinate order $(t,x)$ in any time-space plane. For a family of bounded fine readings $F$ in a fixed bounded box $B$ compactly in positive time, there is a linear **projection onto the field space** $\mathcal P F$ in any common limiting reflected space constructed below. With $K_i$ the three self-adjoint rotation derivatives, there is an angle $\theta>0$ depending only on $B$ such that
$$
 \boxed{\quad \|e^{\pm\theta K_i}\mathcal P F\|
           \le \lim_{\mathcal U}\|F\|_\infty,\qquad 1\le i\le3 .\quad} \tag{1}
$$
The right side is an ordered limit along any chosen refinement as in §2, and the readings can depend arbitrarily on cutoff and period. The estimate is on the projection, with no claim of full rotation covariance for arbitrary cutoff observables. In §5 we show that the approximations to a point word converge in all three rotation graph norms **after projection**. This permits an energy-density test without a prescribed speed of convergence in the width of a spectral interval.

## 2. Embedding by strict smearing

For readings of bounded physical support strictly inside the positive-time half write
$$
                   (F,G)_N=\mathbb E[(\Theta F)G] .
$$
Here $N$ abbreviates the two indices, and $\Theta$ includes conjugation. Ordinary lattice reflection positivity applies. Choose a common ultralimit $\lim_{\mathcal U}$ along the ordered limits. For example take nonprincipal ultrafilters separately on the mesh and period subsequences and first take the mesh limit at each period. Equivalently use the resulting product ultrafilter. All inequalities that hold eventually in the ordered sense hold there. One can also choose ultrafilters concentrating on selected subsequences. All readings and inequalities can be restricted to large enough periods and fine enough meshes at each such period. Use families whose reflected norms are bounded on a set of the ultrafilter, identifying vectors of zero limiting distance, and complete. Cauchy–Schwarz makes this a Hilbert space. The use of the common limit merely permits simultaneous choices of scalar products.

For a smooth compactly supported joint smearing $A$ of an ordered word in the strict positive-time domain, let $A_N$ use the corresponding lattice Riemann sum of the true cutoff readings, with the mesh volume in each slot. The norm and every cross product of two such families converge to the continuum OS products. Indeed the reflected and original lists are strictly separated and their smearings together form a joint test. Use the reality and reflection laws and the [ordered extraction](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Extraction/Limits.lean). This includes sums, the empty word and comparison between representatives. By smoothness, such smearings are dense in the strict word space. Thus these families define an isometry $J$ into the limiting Hilbert space. Set
$$
              \mathcal P F=J^*[F],\qquad
              \langle\mathcal P F,A\rangle
                   =\lim_{\mathcal U}(F,A_N)_N .
$$
In particular $\|\mathcal P F\|\le\lim_{\mathcal U}(F,F)_N^{1/2}$. We do not need norm convergence of an unsmeared lattice point word at coincident spatial projections. 

For fixed translations $S(t,x)$ of the observation, $t\ge0$, rounding the displacement to sites, one has for bounded $F$
$$
       \mathcal P(S(t,x)F)=e^{-tH+i x P_i}\mathcal P F.             \tag{2}
$$
Move the shift to the other slot of the reflected form. It becomes the shift $(t,-x)$ of the smeared word. A translation of a smooth test by a rounded vector can be replaced by its real limiting translation in reflected norm. For this step, on compact supports with strict time margins the [separated reflected bound](WILSON_THERMAL_HOLE.md#2-a-uniform-column-estimate-from-time-repetitions) bounds the reflected norm of every point reading by a common constant, eventually. Multiply it by the mesh-weighted $\ell^1$ error of the two smooth tests, which tends to zero. Exact integer physical displacements need neither replacement. Equation (2) also holds for translating backwards *in the sense that* one can first translate a reading backwards within positive time and then use (2) with the positive return displacement.

## 3. A signed quarter-turn controls the exponential

Let $a=\pi/2$ and $\epsilon=\pm1$. Suppose a bounded observation $G$ lies strictly in $t>0,\ -\epsilon x>0$, with fixed margins. Let $A$ be a strict positive-time smearing supported compactly in
$$
              0<t_1<\dots<t_k,\qquad
              0<-\epsilon x_1<\dots<-\epsilon x_k .
$$
The relation $e^{\epsilon aK_i}A=A_{\epsilon a}$ follows by integrating (1) of the quadrant proof in graph norm. The two maps of a point list to the vector and to its rotated vector are continuous there. At the lattice level $R_{\epsilon a}$ is an **exact signed permutation**. In the [cutoff orientation formula](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Extraction/LatticeFamily.lean), Family.oriented uses the pointwise identity Family.rotated before integration. Thus the change of variables applies in the presence of an arbitrary extra reading. The [rotation law on the label quotients](https://github.com/yang-mills-group/YM/blob/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM/Euclid/Stress.lean) agrees with this signed action. Use these representatives to smear $A_{\epsilon a}$. On fixed compact supports lattice sums can be reindexed exactly for all large periods, away from the boundary of a centered fundamental domain.

Change the entire lattice by $R_{-\epsilon a}$. As $R_{-\epsilon a}\Theta=\Theta R_{\epsilon a}$, this gives
$$
       \langle\mathcal P G,e^{\epsilon aK_i}A\rangle
                            =\langle\mathcal P (R_{\epsilon a}G),A\rangle.
                                                                    \tag{3}
$$
The rotated reading lies inside positive time. The equality extends by narrow smearing to every point word satisfying the two strict inequalities, hence to the quadrant core. By self-adjointness and that core,
$$
       \mathcal P G\in\operatorname{Dom} e^{\epsilon aK_i},
       \qquad e^{\epsilon aK_i}\mathcal P G
                         =\mathcal P (R_{\epsilon a}G).             \tag{4}
$$
In particular its norm is bounded by the limiting sup norm of $G$. Hölder in the spectral measure gives the same bound for $e^{\epsilon s K_i}$ for $0\le s\le a$.

## 4. Two shifts give both signs in one box

Pick $0<d<\inf_B t$ and $R>\sup_B |x|$ for all three axes. Choose $0<\theta<a$ with $d\cos\theta>R\sin\theta$. At the lattice level translate $F$ by $(-d,-\epsilon R)$, using rounded shifts, to get $G$ as in §3. Its return in (2) gives $\mathcal P F=T(d,\epsilon R)\mathcal P G$ where $T(t,x)=e^{-tH+i xP_i}$. For a word in the core for $e^{\epsilon\theta K_i}$, write
$$
 (v,w)=R_{-\epsilon\theta}(d,-\epsilon R)
      =(d\cos\theta-R\sin\theta,-\epsilon(d\sin\theta+R\cos\theta)).
$$
The first coordinate is positive. Both endpoint placements of the translated word remain in the strict time region, since their added times are $v$ and $d$. Thus (1) of the quadrant proof gives the identity
$$
 \begin{aligned}
 \langle\mathcal P F,e^{\epsilon\theta K_i}A\rangle
   &=\langle\mathcal P G,T(d,-\epsilon R)A_{\epsilon\theta}\rangle\\
   &=\langle\mathcal P G,e^{\epsilon\theta K_i} T(v,w) A\rangle\\
   &=\langle e^{\epsilon\theta K_i}\mathcal P G,T(v,w) A\rangle .
 \end{aligned}
$$
Since $\|T(v,w)\|\le1$, the core property and (4) prove (1), separately for each sign. In particular this argument never passes an unbounded exponential across a translation on an unspecified vector.

## 5. Convergence of the primary approximations on a fixed box

Fix a word $A$ strictly inside $B$, of fixed length $k$ and labels, at strictly increasing times. Approximate it at placements on level $h$ embedded into every finer level. Choose these placements with the individual coordinates pairwise distinct for each axis. Write $A^h$ for the continuum word at those positions. The positions approach those of $A$, all the relevant time distances have fixed positive margins, and the sampling cones fit in $B$ for large $h$. Use the notations $V_N^h,V_h$ for the true fine reading there and the joint sampled approximation conditional on the fine field. In particular $V_h$ is still a family varying with both indices of the extraction.

For each fixed such $h$,
$$
                         \mathcal P V_N^h=A^h .                      \tag{5}
$$
Indeed test against a smooth strict positive-time smeared word in §2. In the mixed reflected pairing remove small neighborhoods of coordinate coincidences in the combined list. The fixed positions of the first word have distinct coordinates under each projection. Everywhere outside the neighborhoods the generic ordered limit applies uniformly on compacta, including for lattice quadrature. For a fixed neighborhood the omitted terms have absolute value bounded by a constant times their mesh volume by the two diagonal estimates and Cauchy–Schwarz. The continuum integral obeys the same limiting omission estimate by smoothness. Send the neighborhood width to zero after the two limits. This proves (5) on a dense set of tests.

By [the adjacent grid comparison](WILSON_REFLECTED_GRID_ERROR.md) at zero extra delay,
$$
       \|\mathcal P V_h-A^h\|\le e^{-b_h^{19}/4},
                   \qquad \|V_h\|_\infty\le e^{k b_h^{27}} .         \tag{6}
$$
Here $b_h$ has the convention of that comparison and tends to infinity. For $A^h$, the two-sided angular paths of all three generators stay within the permitted positive-time region on a common interval $[-r,r]$ with $r>0$ independent of large $h$, by strict ordering. The norms of the rotated words there are bounded by compactness and smoothness. Decrease $r$ to be at most $\theta$ from (1). Thus for the difference $D_h=\mathcal P V_h-A^h$,
$$
              \|e^{\pm r K_i}D_h\|\le e^{k b_h^{27}}+C .
$$
Apply [the spectral split](WILSON_QUADRANT_CORE.md#4-the-energy-inequality-on-a-larger-domain) with $L=(k+1)b_h^{27}/r$. The result is
$$
        \|K_i D_h\|\le
        L\left[e^{-b_h^{19}/4}
                      +\sqrt2\,e^{-b_h^{27}}(1+C)\right]\to0 .       \tag{7}
$$
Finally $A^h\to A$ in these graph norms by the derivative rule at the point placements. This proves
$$
  \boxed{\displaystyle
   \mathcal P V_h\longrightarrow A\quad\text{in norm and in the
                      graph norms of all three }K_i .}              \tag{8}
$$

All estimates on the limiting differences are uniform in the choice of ordered ultralimit. Equations (4) and (8) of this note and the density inequality give, for every $M>0$,
$$
                  \sqrt{\rho_{\mathcal P V_h}(M)}
                                       \longrightarrow\sqrt{\rho_A(M)}.
$$
The convergence is uniform for $M$ in compact positive intervals. In particular a nonzero continuum density can be detected using **one fixed finite approximation level**. It need not rise when the energy window shrinks. This is the point of using both signed quarter-turns. Norm convergence alone would not suffice at one energy.

