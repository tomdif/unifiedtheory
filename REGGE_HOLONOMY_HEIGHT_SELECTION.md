# What a positive holonomy measurement selects on the nine-simplex star

A positive squared Ricci measurement selects both linear interior heights of the centered four-dimensional star at every positive radius ratio. The curvature entering it is the actual hinge rotation angle divided by its circumcentric dual area. This prescription leaves a nonzero Weyl curvature. Minimizing the sum of squared rotation angles selects different heights. A known circumcentric Cartan measurement gives an independent geometric construction of the edge equations on arbitrary nondegenerate shapes. The selection statements below treat shapes as variables of a classical positive potential. Quantizing their motion and deriving which readout a microscopic ground state couples to require additional dynamics. [Geometry of the stationary insertion](REGGE_STATIONARY_INSERTION.md)

## Three rotation measurements

Let \(a,b>0\) be the two squared circumradii. The boundary probe adds \(u\) to all squared cross-edge lengths. Use first-order squared radial lengths \(a+\alpha u,\ b+\beta u\) at the centered insertion. The fifteen interior triangular hinges \(Oij\) give three symmetry classes with multiplicities \(3,3,9\). An oriented normal holonomy reads their signed deficit \(\delta_h\) near zero. The derivatives are

\[
 \delta'_{AA}=\frac{3\sqrt3\,\beta}{b},\quad
 \delta'_{BB}=\frac{3\sqrt3\,\alpha}{a},\quad
 \delta'_{AB}=\frac{6(\alpha+\beta-1)}{\sqrt{ab}}.
\]

For a pure \(AA\) hinge, project the two opposite \(B\) rays perpendicular to its plane. The cross Gram entries are \(w=(\alpha+\beta-1)u/2\), so this projection changes their Gram entries only at second order. Their leading angle cosine is \(1-3b/[2(b+\beta u)]\), with three simplices around the hinge. For a mixed hinge the two opposite rays have projected squared norms \(3a/4,3b/4\) at zero. Subtracting their projections onto the two hinge rays gives a mixed entry \(9w/4+O(u^2)\), with four simplices around the hinge. Differentiating the angles gives the three formulas.

For any independent positive hinge costs with quadratic coefficient \(w_h\delta_h^2\), write \(w_A,w_B,w_M\) for the three class averages at zero. Near the symmetric shape their least-squares fit gives

\[
 \frac{\alpha}{1-\alpha-\beta}=\frac{4a}{b}\frac{w_M}{w_B},\qquad
 \frac{\beta}{1-\alpha-\beta}=\frac{4b}{a}\frac{w_M}{w_A}.
\]

It agrees with the stationary height slopes \((a^2,b^2)/D\), \(D=a^2+ab+b^2\), precisely when \(w_A=w_B=4w_M\). These conditions also apply to a positive Wilson-loop energy with the same leading angle-squared coefficients. Ordinary volume-weighted curvature-square costs \(w_h\propto A_h/A_h^*\) give relative weights \(a/(3b),b/(3a),1/6\). Equal weight gives \((2/11,8/11)\) at \(a=1,b=2\), while the stationary pair is \((1/7,4/7)\).

## Circumcentric sectional curvatures choose the heights

At the flat center, the simplex built from a pair in each triangle has circumcenter \(-A_i-B_j\), where \(i,j\) denote the missing vertices. This point is equidistant from \(O\) and all four simplex vertices. Both missing vertices are strictly outside the corresponding circumsphere at all \(a,b>0\). Consequently the circumcentric normal polygons for \(AA,BB,AB\) hinges are respectively an equilateral triangle of area \(3\sqrt3 b/4\), an equilateral triangle of area \(3\sqrt3 a/4\), and a rectangle of area \(3\sqrt{ab}\). To first order in \(u\) their areas can be taken at zero strain since all initial deficits vanish. The holonomy in each normal plane gives its sectional curvature slope,

\[
 K_A=\delta'_{BB}/A^*_{BB}=4\alpha/a^2,\qquad
 K_B=\delta'_{AA}/A^*_{AA}=4\beta/b^2,\qquad
 K_M=\delta'_{AB}/A^*_{AB}=2(\alpha+\beta-1)/(ab).
\]

Here \(A,B\) on \(K\) indicate the **normal** plane. There are two pure bivector components and four mixed ones in four dimensions. Under \(D_3\times D_3\), the two pure bivector lines and the four-dimensional mixed representation are pairwise inequivalent real irreducibles. An invariant algebraic curvature operator is therefore determined by the three entries above. Its Ricci tensor equals \(K_A+2K_M\) on the \(A\) plane and \(K_B+2K_M\) on the \(B\) plane. Using the positive norm

\[
 2(K_A+2K_M)^2+2(K_B+2K_M)^2
\]

gives a zero minimum at the unique pair \(\alpha=a^2/D,\ \beta=b^2/D\). Its measured curvature slopes are \(K_A=K_B=4/D,\ K_M=-2/D\). These are genuine nonzero Ricci-flat curvature components. By contrast the invariant full curvature norm, proportional to \(K_A^2+K_B^2+4K_M^2\), has a different minimum whenever \(a\ne b\).

The symmetry assumption matters for tomography. On an orthogonal pair of triangle planes choose a symmetric tensor \(S\) supported in its cross block. The algebraic curvature tensor \(g\mathbin{\owedge}S\) has zero sectional readout on either pure plane and on every split mixed plane spanned by one ray from each block. Nevertheless its Ricci tensor is \(2S\) in four dimensions. Thus these hinge data cannot recover every component of an arbitrary nonsymmetric ambient Ricci tensor.

## A signed edge observable on a general cell

There is a separate way to implement the linear selection without assuming the Regge action as an input. Given an edge \(e\) in a triangular hinge \(h\), measure the signed in-plane distance from the edge midpoint to the circumcenter of the triangle, positive toward its opposite vertex. This lever arm is \(d_{eh}=(\ell_e/2)\cot\theta_{eh}\), with \(\theta_{eh}\) the angle opposite \(e\). Transport around the hinge measures its signed normal rotation. The Hodge dual of the moment of this rotation with the measured lever arm lies along \(e\). Summing the projected contributions gives the established simplicial Cartan moment. [Gentle, Kheyfets, McDonald and Miller, Eqs. (5)–(12)](https://arxiv.org/pdf/0807.3041)

\[
 M_e=\sum_{h\supset e} d_{eh}\delta_h .
\]

The ordinary triangle identity \(\partial A_h/\partial\ell_e=d_{eh}\), with other lengths held fixed, and the Euclidean Schläfli relation show *afterward* that \(M_e\) is the exact radial length derivative of the Regge action. In any local nondegenerate branch near zero deficit one may therefore use the positive potential \(\sum_{e\ {\rm radial}} |M_e|^2\). Its zero set coincides with all six interior stationarity equations. The local branch in the cited stationary-insertion calculation attains this minimum. The individual hinge contributions are added with their signs before squaring. In particular, a scalar trace of each holonomy only measures a cosine and loses the required orientation. This is an alternative geometric representation of the vacuum equation and specifies a particular detector.

For a bounded readout use the skew part of each oriented rotation, replacing \(\delta_h\) by \(\sin\delta_h\). It gives the same linear height selection. Its difference from the logarithmic angle is observable on the exact stationary branch already at cubic order. Per \(OA\) and \(OB\) edge the two sine moments there are

\[
 M_A^{\sin}=-\frac{27\sqrt a\, b^2(3b-4a)}{2D^3}u^3+O(u^4),
 \quad
 M_B^{\sin}=-\frac{27\sqrt b\, a^2(3a-4b)}{2D^3}u^3+O(u^4).
\]

Indeed \(\sum_h d_{eh}\delta_h=0\) on this branch and the remaining cubic is \(-\sum_h d_{eh}(0)(\delta'_h)^3/6\). At an \(OA\) edge the two pure arms are \(\sqrt{3a}/2\) and the three mixed arms are \(\sqrt b/2\); the \(OB\) formula interchanges \(a,b\). At least one of the cubic readouts is nonzero at every positive radius pair.

The numerical check computes simplex circumcenters directly, projects opposite rays onto each hinge-normal plane, and solves the resulting least-squares systems. On a nonsymmetric skew star with independently perturbed boundary and interior lengths the direct signed circumcenter moments matched all six action derivatives within \(1.2\times10^{-14}\). Halving the perturbation reduced the sine-to-log difference by approximately eight. [Independent holonomy and edge-moment checks](scripts/tensor_regge_holonomy_heights.py)

## A finite positive ground-energy measurement

For each interior edge give a finite ancillary system two normal-plane states for each incident hinge path. Prepare a source vector and analyze a different output, using \(D_e=\sum_h|d_{eh}|>0\),

\[
 |s\rangle=\sum_h\sqrt{|d_{eh}|/D_e}\,|h,0\rangle,\qquad
 |b\rangle=\sum_h\operatorname{sgn}(d_{eh})
                  \sqrt{|d_{eh}|/D_e}\,|h,1\rangle .
\]

Let \(U\) act on each path by the measured normal-plane holonomy in the corresponding oriented rails. Its single interference amplitude is \(\langle b|U|s\rangle=M_e^{\sin}/D_e\). With \(p_e=|\langle b|U|s\rangle|^2\), the positive Hamiltonian and its lowest eigenvalue are

\[
 H_e=\Delta(I-|s\rangle\langle s|)+U^\dagger |b\rangle\langle b|U,\qquad
 E_e=\frac{\Delta+1-\sqrt{(\Delta+1)^2-4\Delta p_e}}{2},\qquad \Delta>0.
\]

Indeed on the span of \(s,U^\dagger b\) the trace is \(\Delta+1\) and determinant is \(\Delta p_e\); the complementary states have energy \(\Delta\). Near a flat shape the ground is simple, and \(E_e=\Delta p_e/(\Delta+1)+O(p_e^2)\). Taking a separate finite ancillary system per edge makes \(\sum_e E_e\) the ground energy for each **common** set of classical shape lengths. Its positive quadratic term is minimized at the linear Cartan zero, reproducing both heights on the centered family. The incident arms enter as physical routing weights and orientation references. An apparatus that records distinguishable hinge outcomes before recombination has a different energy. The calculation does not assign a kinetic energy or a quantum ground state to the shape lengths themselves. The executable also diagonalizes all six finite meters on a skew configuration and checks this eigenvalue formula.
