# The explicit normalization factors of a Wilson step

[Progress](WILSON_MASS_GAP_PROGRESS.md) · [Trial curve](WILSON_SEQUENCE_SELECTION.md) · [Checks](scripts/wilson_vacuum_token.py) · [Record](data/wilson_vacuum_token.json)

We compute the part of the flat-field log push that contains the noise normalization, the Gaussian volume and the incoming vacuum. The separate regular sum in the flat-field formula still needs its own estimate.

Use the defining representation of $SU(2)$ and the [pinned source tree](https://github.com/yang-mills-group/YM/tree/55ba9fc36293b3f4d52c6b1f813169a0be76ee98/submissions/openai-20261028/submission/YM). The paths below are relative to that tree. We use its real one-step identity and trial parametrization as hypotheses. We inspected the source without rebuilding it.

## 1. What varies in the token

Take a step from $V_f$ fine sites to $V_c$ coarse sites. Write $M=4V_c$ for the number of coarse bonds and $J$ for the number of fine bonds free after the specified forest gauge, so $J\le4V_f$. Fix the step data, forest, chart, hat coefficient and other recipe parameters across trials. Let $\beta$ be the **actual finer** coefficient, $v_f$ the incoming vacuum per fine site and $\kappa>0$ the penalty. For probability Haar put
$$
  p(u)=1-\tfrac12\operatorname{Tr}(u),\qquad
  A(t)=\int_{SU(2)}e^{-t p(u)}\,du .
$$
On real trials the logarithm of the token is
$$
 \boxed{\displaystyle
   \log T= V_f v_f+C_0-M\log A(\kappa\beta)
                            -\frac{3J}{2}\log\beta .}                 \tag{1}
$$
The constant $C_0$ can depend on the step and both volumes. It cancels exactly in a comparison between trials.

* In `PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Song/Embassy.lean`, the definitions are `Song.token` and `weighty`. The former is the product of the sector prefactor, $\exp(V_f v_f)$ and the deducted factor. The latter divides the logarithm of this product by $V_c$.
* By `Next/FLUCTUATIONS/Sector.lean` and the definitions of `penaltyWeight` and `penaltyZ` in `RG/Block.lean`, the prefactor is $A(\kappa\beta)^{-M}$.
* In `AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Fact.lean` the deducted factor is the $J$th power of the chart measure times $\exp(-\log\det(\mathrm{plate})/2)$. In that directory `Steam.lean` and `Peak.lean` give the measure as a fixed scale times $(\sqrt{2\pi}\,\beta^{-1/2})^3$. The color dimension is three. The plate is that of the empty-sector prism at the flat field, defined in `PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Sward/Greenbelt.lean`. Its arguments are fixed here, including the hat parameter. The actual $\beta$ enters the deducted factor separately. The chosen forest may be held fixed in the identity. Thus the determinant term is constant in (1).

## 2. A uniform complex disk for the one-bond denominator

For every real $t>0$, the law of $Y=t p(U)$ tilted by $e^{-t p(U)}$ has density proportional to
$$
        y^{1/2}e^{-y}\sqrt{(2-y/t)_+},\qquad y>0.
$$
Indeed the unit quaternions carry the uniform measure of the three-sphere and their real part $x$ has density $(2/\pi)\sqrt{1-x^2}$ on $[-1,1]$. Change variables by $y=t(1-x)$. Relative to a gamma law of shape $3/2$ and rate one the multiplier is decreasing. Every increasing integrable function has smaller expectation under the tilted law, by the sign of the covariance with this multiplier. The sign follows by expanding the product of differences in two independent copies. Thus for $|w|\le1/8$,
$$
 \left|\frac{A(t(1+w))}{A(t)}-1\right|
   \le \mathbb E_t(e^{|w|Y}-1)
   \le (1-|w|)^{-3/2}-1 < \tfrac14 .                            \tag{2}
$$
This proves a holomorphic logarithm of the ratio, vanishing at zero, of modulus at most $\log(4/3)$. The estimate is uniform in the penalty.

## 3. Along the prescribed trial curve

Use the coordinate of `FullVolume/Stage/Coup.lean`, lemma `coupons`. Suppose
$\beta(z)=\sum_{j\ge0}a_j z^j$ with $\sum|a_j|\le16H_f$ and $\beta(0)\ge H_f/2>0$. Then
$$
   \left|\frac{\beta(z)}{\beta(0)}-1\right|
                \le32|z|\le1/8\qquad(|z|\le 1/256).
$$
Write $L$ for the right side of (1) with the incoming term $V_f v_f$ removed. On this disk (2) and the ordinary logarithm series imply
$$
  |L(z)-L(0)|\le 4V_c\log(4/3)+6V_f\log(8/7) \le 2 V_f .          \tag{3}
$$
In particular $|L''(0)|\le 4\cdot256^2 V_f$. This conclusion does not presume a complex definition of the incoming vacuum. Both logarithms are continued from ratios at the real center.

One can also work on the real axis. At $t=\kappa\beta$, $-t(\log A)'(t)=\mathbb E_t Y\le3/2$ and $0\le t^2(\log A)''(t)=\operatorname{Var}_t Y\le15/4$. These follow from the same comparison and differentiation of the compact integral. The bounds $|\beta'(0)|/\beta(0)\le32$ and $|\beta''(0)|/\beta(0)\le64$ now give $|L''(0)|\le22272 V_f$ by the chain rule.

The [finite checks](scripts/wilson_vacuum_token.py) exercise the normalization and gamma inequalities. They do not verify the input construction or the remaining regular sum.
