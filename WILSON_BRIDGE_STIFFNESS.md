# One static bridge test with a dimensionless threshold

29 December 2026 · Conditional implication for review · [Single step](WILSON_MIDPOINT_TRANSFER.md) · [Four cuts](WILSON_ONE_ANGLE.md) · [Free bridge](WILSON_PINNED_GAUSSIAN_PROFILE.md)

## 1. One time sampled inside a strip

Use the actual refining isotropic $SU(2)$ Wilson periodic cubes of the [four-cut implication](WILSON_ONE_ANGLE.md#1-the-remaining-dynamical-estimate-on-this-route). Write $D$ for ticks per physical unit, $P$ for physical side, $b$ for the coefficient multiplying the half trace. The following implication to a four-cut variance estimate is purely finite. For the subsequent **selected** physical conclusion assume the local analytic, repair, sampled-history, pressure, approximation, phase and reconstruction hypotheses there, all on the same sequence. The variant using [reference patch repair](WILSON_REFERENCE_PATCH_GAP.md) is available at its stated spacings and with its own inputs.

Fix one positive integer length $\ell$, put $n=\ell D$, and let $X_j$ denote the complete spatial slice at tick $j$. Use $I=(X_0,X_{3n})$ as data. Independently sample $J$ uniformly in $\{n,\ldots,2n-1\}$. At the crossing from tick $J$ to $J+1$, use common frames and form the quaternion midpoint $M$ as in [the single-step identity](WILSON_MIDPOINT_TRANSFER.md#1-two-different-end-weights-are-allowed), taking $u=0$.

Let $a:[1,2]\to[0,\infty)$ be bounded and Riemann integrable. Use any smooth real $|H(M,I,J)|\le1$ with bounded midpoint derivatives, gauge invariant on this common frame and independently on the distant pins. It may vary arbitrarily with the regulator. Write
$$
   \delta_{P,D}=\sup_H\left\{
       \mathbb E\left[a(J/n)\operatorname{Var}(H\mid I,J)\right]
                          -\frac n b \mathbb E|\nabla_M H|^2\right\}.
                                                                    \tag{1}
$$
A sufficient **open** estimate is
$$
   \boxed{\displaystyle \limsup_{P\to\infty}\limsup_{D\to\infty}\delta_{P,D}=0,
        \qquad A=\int_1^2 a(t)\,dt>\log 4 .}                       \tag{2}
$$
Under (2) and the stated inputs the selected positive spectrum has lower bound
$$
       \boxed{\displaystyle m_{\rm sel}\ge
                 \ell^{-1}\operatorname{arcosh}(e^{A/2}/2).}       \tag{3}
$$
A constant $a=1.4$ would suffice. A constant $a=2\log(5/2)$ would give $(\log 2)/\ell$. A nonconstant choice suggested by the free calibration is $a(t)=1/t+1/(3-t)+w(t)$ with **positive integral** of $w$ and $a\ge0$. Thus an improvement on a set of times of positive measure can pay for a loss elsewhere. There is no derivative in the two full pin fields and no spatial derivative in any other time slice. The cost of sampling the actual midpoint law still involves Wilson dynamics in the rest of the cube.

## 2. The accumulated cost has no mesh factor

Take an invariant real $|f(X_n,I)|\le1$. For $j=n,\ldots,2n$ put
$$
    f_j=\mathbb E[f\mid X_j,I],\qquad B_j=\mathbb E\operatorname{Var}(f_j\mid I).
$$
Conditional on $I$ the intervening steps have the ordinary bridge law, so $f_{j+1}=\mathbb E[f_j\mid X_{j+1},I]$. In temporal gauge on the one crossing the conditional mean is unchanged. To see this, integrate the rest of the strip first. Its two factors are invariant at the inner ends since each side contains at least one further projected step. Transporting the second field by the intervening time links rotates its independent frame. The conditional mean with that field in the common frame is invariant by simultaneous rotation of both fields and change of variable on the integrated side. Thus it gives the same function on the original second cut. The smoothed observations $G_j$ from [§2 of the single-step proof](WILSON_MIDPOINT_TRANSFER.md#2-the-two-projections-and-the-sharp-constant) have precisely the allowed invariance.

Write $a_j=a(j/n)$ and let $e_j$ be the nonnegative supremum in (1) with $J$ fixed to $j$. Then $\sum_j e_j=n\delta_{P,D}$ since a separate test can be chosen at each of finitely many positions. If $a_j>0$ apply (3) of that proof with $\kappa=b a_j/n$ and $\epsilon=e_j/a_j$. Since $1-(1+z/2)^{-2}\le z$ for $z\ge0$, we obtain
$$
    B_{j+1}\le (1+a_j/(2n))^{-2}B_j+ e_j/n .
$$
At $a_j=0$ use conditional Jensen. Iterating gives the finite bound
$$
       B_{2n}\le Q_n B_n+\delta_{P,D},\qquad
       Q_n=\prod_{j=n}^{2n-1}(1+a_j/(2n))^{-2}
                          \ \longrightarrow\ e^{-A}.              \tag{4}
$$
In fact it suffices in (1) to test **one specified weighted prediction** per $f$. With $q_j=(1+a_j/(2n))^{-2}$ use
$$
 H_j=\sqrt{w_j}G_j,\qquad w_j=\frac{n(1-q_j)}{a_j}\prod_{l>j} q_l
                     \ \in[0,1],
$$
where the product stops at $2n-1$ and use zero at $a_j=0$. Indeed the single-step calculation gives $B_{j+1}-q_j B_j\le(1-q_j)[V(G_j)-n\mathbb E|\nabla G_j|^2/(b a_j)]$, retaining the signed defect. Its proof uses (4)–(5) there and the completed square, which permit a signed value of the error on this one test. The two terms also cancel if $A=B$ in the notation there and the error is chosen at equality. Multiply by the remaining product and sum. This proves (4) with just these tests. No lower bound on $B_n$ was needed.

## 3. From the strip to an energy

We have
$$
 \mathbb E\operatorname{Var}(f\mid X_{2n},I)=B_n-B_{2n}.
$$
Thus (4) yields [the four-cut estimate](WILSON_ONE_ANGLE.md#1-the-remaining-dynamical-estimate-on-this-route) with $\rho=e^{-A/2}<1/2$ and uniform additive error $\delta_{P,D}+|Q_n-e^{-A}|$, which proves (3) under the inputs of §1. In particular the strictly positive lower bound for one strip is used to control many translates in the **original** law. One must still remove readings insensitive to all the individual cut updates. This is the role of the repair and local hypotheses of that implication.

For a second version use [the longer bridge argument](WILSON_SHARP_TIME_RATE.md) with $\ell$ even. Keep its exterior and field inputs. In place of the fixed-box removal input it suffices to have (1) with a vanishing deficit also on each of its fixed longer strips between pins, with **any** positive integral at each of these further lengths. More precisely use pins at $0,(p+q)n$, and sample $j=pn,\ldots,qn-1$ for the successive Fibonacci pairs $p,q$ specified there. Use $a$ on $[p,q]$ with the same factors $a(j/n),n/b$ and the same normalized average. The error in (4) is now multiplied by $q-p$, fixed on that strip. A positive integral gives a limiting squared contraction less than one. If two bits on opposite inner cuts and the pins agree with probability tending to one, the prediction error on the other side tends to zero. Hence by the contraction their variance conditional on the pins vanishes. Rounding the conditional mean at $1/2$ makes error at most twice that variance. This verifies the qualitative agreement input for each required length.

## 4. Variants of the cost

At a fixed partial noise level $u<1$, use $M_u$ and replace $n/b$ in (1) by $(1-u)n/b$. One may also use the larger cost with [higher derivatives](WILSON_MIDPOINT_TRANSFER.md#4-an-exact-stronger-form-of-the-gradient-cost). At zero noise one may use readings of both adjacent slices with their **sum of round-gradient costs**, replacing $n/b$ with $2n/b$ in (1) by the two tangent projections. In each case the same integral threshold suffices.

The proof does not require a lower bound for arbitrary functions of the complete four-dimensional field, a change in the coupling, or equality of two infinite-volume vacua. It does require a quantified improvement on the massless calibration. No such Wilson improvement follows just from the factorization of the crossing.
