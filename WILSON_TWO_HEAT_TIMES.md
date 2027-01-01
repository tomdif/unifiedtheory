# Opposite records measured at two independent heat times

29 December 2026 · Finite identity · [Gauge estimate](WILSON_FOUR_LINK_SCORES.md) · [Wilson test](WILSON_RANDOM_LINK_INFORMATION.md) · [Status](WILSON_MASS_GAP_PROGRESS.md)

## 1. An exact mean square, with no optimal predictor to choose

Take two nonempty finite records $A,C$ of $SU(2)$ links with joint continuous positive density $p$ against product probability Haar. Use $m,n$ for the numbers of links. Smooth independently on the two sides with the round unit-sphere heat generator $\Delta$ on each link. Write
$$
  p_{s,t}=\exp(s\Delta_A+t\Delta_C)p,\qquad
       \Delta_A=\sum_{i\in A}\Delta_i,\quad
       \Delta_C=\sum_{j\in C}\Delta_j ,
$$
with the convention $\Delta x_\alpha=-3x_\alpha$ on quaternion coordinates. The records need not be independent before smoothing.

Choose $i,j$ independently uniformly on their respective sides. Draw independent exponential times $s,t$, each of rate 24. Given the times, draw the full smoothed output $Y$ with density $p_{s,t}$. Define a three-by-three real tensor at this output,
$$
                Z=e^{12(s+t)}\nabla_i\nabla_j\log p_{s,t}(Y).
$$
Use left multiplication frames of unit imaginary quaternions and the squared Frobenius norm. Then
$$
         \boxed{\displaystyle
                     I(A;C)=\frac{mn}{288}\mathbb E\|Z\|^2 .}       \tag{1}
$$
Information is in nats. Only the choice of sampling weights uses the exponent 12. The [next estimate](WILSON_FOUR_LINK_SCORES.md) explains why this choice gives a bounded observation under suitable hypotheses on gauge fields. The exponential times are auxiliary independent noise strengths. They have no identification with Wilson time or resampling time.

## 2. Mixed differentiation of entropy

The entropy calculation is related to [heat derivatives of information](https://arxiv.org/abs/1801.06968). Here a separate time for each record gives a positive expression without a difference of two second-order quantities.

For $f=p_{s,t}$ with both times strictly positive, put $\Phi(s,t)=\int f\log f$. Integration on the product of spheres gives
$$
        \partial_s\Phi=-\int f|\nabla_A\log f|^2,\qquad
        \partial_t\partial_s\Phi
                  =2\int f|\nabla_C\nabla_A\log f|^2.              \tag{2}
$$
For the second identity take one scalar component $u$ of $\nabla_A f$. Both $u$ and $f$ evolve by $\Delta_C$ since the derivative uses the other factor. Differentiating $\int u^2/f$ gives
$$
        \int 2(u/f)\Delta_C u-(u/f)^2\Delta_C f
               =-2\int f|\nabla_C(u/f)|^2 .
$$
Sum the components. All differentiations take place on compact products with smooth positive density. This proof avoids a curvature term because each derivative in the second operation acts along the other record.

Integrate (2) over $[\epsilon,T]^2$. As $\epsilon\downarrow0$ and $T\uparrow\infty$ the four corner terms give the initial joint $\Phi$ minus the two corresponding marginal integrals, plus zero. Indeed the heat in a whole side converges uniformly to Haar averaging on that side, and at zero it converges uniformly to the initial continuous function. Uniformity with the other heat present follows by supremum contraction. Thus the integral of (2) over the positive quadrant equals $I(A;C)$ by monotone convergence. Sampling with density $24^2 e^{-24(s+t)}$ and averaging the link indices proves (1).

More generally use any independent rates $\lambda,\mu>0$ with the weight $\exp((\lambda s+\mu t)/2)$ in $Z$ and coefficient $2mn/(\lambda\mu)$. There is no hypothesis on how one side of a record is ordered or on whether a conditional sampler is fast. Large global information can come from a very small per-pair mean square. Dropping the factor $mn$ would invalidate the test.

## 3. A four-copy formula

Suppose given some latent data $L$ the smoothed side records have separate positive differentiable likelihoods $F_s(Y_A\mid L)$ and $G_t(Y_C\mid L)$. Suppose differentiation through the mixture is valid. Write $u=\nabla_i\log F_s$ and $v=\nabla_j\log G_t$. Then
$$
       Z=e^{12(s+t)}\operatorname{Cov}(u,v\mid Y,s,t).
$$
This follows by differentiating the joint likelihood twice, with the two derivatives acting on distinct factors. It also holds if the latent data are chosen according to the requested pair, provided the smoothed marginal remains the same.

Given the complete smoothed observations, times and chosen pair, take four conditionally independent draws of the latent data. Set $U_k=e^{12s}u_k,\ V_k=e^{12t}v_k$. The random variable
$$
      \frac14\langle U_1-U_2,U_3-U_4\rangle
               \langle V_1-V_2,V_3-V_4\rangle
$$
has conditional mean $\|Z\|^2$ by expanding two independent estimates of the covariance. This is a signed estimator. Its identity requires the true conditional draws. In particular replacing them by four unconditional samples gives a different experiment.

[Calibration](WILSON_SCORE_CALIBRATION.md) · [Checks](scripts/wilson_two_heat_checks.py) · [Record](data/wilson_two_heat_checks.json)

