# Total variation for one Wilson link

1 January 2027 · Direct estimate for the defining half-trace of $SU(2)$ · [Three-cylinder test](WILSON_MARKED_CUT.md#test-2-three-cylinders-at-one-spatial-volume)

## 1. Statement

Identify the group with the unit quaternions $S^3\subset\mathbb R^4$. Write $\nu$ for probability Haar, which is uniform surface measure, and put
$$
       d\nu_h(u)=Z(|h|)^{-1} e^{h\cdot u}d\nu(u),
       \qquad \mu=\frac4{3\pi},\qquad R=\frac{21}{20}.
$$
Total variation is the supremum of the absolute probability difference over events. For every unit $l$, writing $X=l\cdot u$, one has
$$
    \mathbb E_h|X-\mathbb E_h X|
      \ \le\ \mu\left(1-\frac{3}{625}(h\cdot l)^2\right)
                  \qquad (|h|\le R).                                \tag{1}
$$
Consequently, if $|h|,|h'|\le R$ and $d=|h-h'|$, then
$$
       \|\nu_h-\nu_{h'}\|_{\rm TV}
          \le \frac{\mu}{2} d\left(1-\frac{d^2}{2500}\right).       \tag{2}
$$
The coefficient $\mu/2$ at zero is sharp by differentiating the tilt at $h=0$.

In the periodic four-dimensional Wilson model with all sides at least three ticks and coefficient $\beta$ multiplying the sum of plaquette half-traces, each free link occurs in six plaquettes. With the other links fixed its conditional parameter is $\beta$ times the sum of six unit vectors, since the half-trace of the oriented plaquette is a unit linear functional of that link. This is also true for an interior spatial link of an open time slab, including in temporal gauge. Changing a neighbor in only one of these plaquettes changes the parameter by at most $2\beta$. Thus for $0\le\beta\le 7/40$ the influence per such change is at most
$$
   \boxed{\displaystyle
       c(\beta)=\frac{4\beta}{3\pi}\left(1-\frac{\beta^2}{625}\right)
                    \le\frac{4\beta}{3\pi}.}                        \tag{3}
$$
Indeed $6\beta\le R$ and the right side of (2) increases on $[0,2R]$. A neighbor occurring in multiple plaquettes can be charged once per occurrence by replacing the unit vectors one at a time. The intermediate fields remain in the same ball.

In temporal gauge there are twelve other spatial-link occurrences from the four spatial plaquettes and two from the two temporal plaquettes, with fixed links omitted when calculating a free row. Hence $14c(\beta)<1$ throughout $0\le\beta\le 3\pi/56$, including the upper endpoint. These are finite single-site estimates. They provide no uniform contraction at diverging $\beta$.

## 2. Radial estimates

Under Haar the density of $X$ on $[-1,1]$ is $f(x)=2\sqrt{1-x^2}/\pi$. Rotation symmetry gives $\mathbb E_0 X^2=1/4$. Integrating the density by the substitution $y=x^2$ gives $\mathbb E_0 |X|=\mu$ and $\mathbb E_0 |X|^3=2\mu/5$.

Let $M(v)=Z'(v)/Z(v)$ for $v>0$. Integrating the derivative of $(1-x^2)^{3/2}e^{vx}$ from $-1$ to $1$ gives
$$
          \frac{M(v)}{v}
              =\frac{1-\mathbb E_{vl} X^2}{3}
              \le\frac14 .
$$
For the inequality, $\mathbb E_{vl} X^2$ is the Haar second moment reweighted by $\cosh(vX)$, which increases with $|X|$. Two increasing functions of the same real variable have nonnegative covariance by multiplying their differences on independent copies and taking expectations. The displayed formula extends continuously to $v=0$, with ratio $1/4$.

Integrating $M(v)\le v/4$ yields $Z(v)\le e^{v^2/8}$. Conversely $Z'(v)=\mathbb E_0[X\sinh(vX)]\ge v/4$. Therefore for $0\le v\le R$,
$$
      1\le Z(v)\le \frac54,\qquad
      \frac15\le \frac1{4Z(v)}\le\frac{M(v)}{v}\le\frac14 .         \tag{4}
$$
All numerical inequalities used here and below are verified in §5.

## 3. Centering a tilted directional reading

Replacing $l$ by $-l$ if necessary, take $a=h\cdot l\ge0$ and put $b=\sqrt{|h|^2-a^2}$. Write $v=|h|$, $Z=Z(v)$ and $s=M(v)/v$ with the continuous convention above. Rotation symmetry gives the mean $m=\mathbb E_h X=sa$. Conditional on $X=x$ under Haar, the three remaining coordinates are uniform on the sphere of radius $\sqrt{1-x^2}$ in $\mathbb R^3$. A unit directional reading of the unit two-sphere is uniform on $[-1,1]$. Thus the tilted density of $X$ is
$$
       \frac{1}{Z} f(x)e^{ax} g(|x|),
       \qquad g(r)=\frac{\sinh(b\sqrt{1-r^2})}{b\sqrt{1-r^2}},
$$
with value one at zero argument. In particular $1\le g(r)\le g(0)$ and $g$ is nonincreasing.

First bound the increase in the uncentered first absolute moment. All covariances on the next lines are under Haar. Since $(g(r)-g(0))\cosh(ar)$ is nonincreasing for $r\in[0,1]$,
$$
 \begin{split}
   Z(\mathbb E_h|X|-\mu)
      &=\operatorname{Cov}_0\big(|X|,g(|X|)\cosh(aX)\big)\\
      &\le g(0)\operatorname{Cov}_0\big(|X|,\cosh(aX)\big)\\
      &\le \frac65\,a^2
                  \left(\frac{11}{20}\mathbb E_0|X|^3
                              -\frac\mu2\mathbb E_0 X^2\right)
       =\frac{57}{500}\,\mu a^2 .                                  \tag{5}
 \end{split}
$$
The last inequality uses $g(0)\le6/5$ and $t^2/2\le\cosh t-1\le(11/20)t^2$ for $|t|\le R$. Apply the upper bound to the first expectation in the covariance with $\cosh(aX)-1$, and the lower bound to the subtracted one.

Next, $Z\mathbb E_h\operatorname{sgn}X=\mathbb E_0[g(|X|)\sinh(a|X|)]\ge a\mu$. For $m\ge0$ centering gives, apart from the null point $x=0$,
$$
          |x-m|=|x|-m\operatorname{sgn}x
                           +2(m-x)\mathbf1_{\{0<x<m\}} .
$$
The integral of the correction against the unnormalized tilted density satisfies
$$
 \begin{split}
       2\int_0^m (m-x)e^{ax}g(x)f(x)\,dx
           &\le \frac2\pi e^{a^2/4+b^2/6}m^2
            \le 2\mu m^2 .                                         \tag{6}
 \end{split}
$$
Indeed $am\le a^2/4$, $g(0)\le e^{b^2/6}$ and $e^{R^2/4}\le4/3$. Hence the reduction due to centering is at least
$$
       Z\big(\mathbb E_h|X|-\mathbb E_h|X-m|\big)
               \ge \mu a^2 s(1-2s)
               \ge \frac{3}{25}\mu a^2 .                           \tag{7}
$$
The last bound uses $1/5\le s\le1/4$, where $s(1-2s)$ increases. Subtracting (7) from (5) leaves a saving of $(3/500)\mu a^2$ before dividing by $Z$. Using $Z\le5/4$ proves (1).

## 4. Variation along a segment

If $d>0$ let $l=(h'-h)/d$ and $h_t=h+t l$ for $0\le t\le d$. The ball of radius $R$ is convex. Differentiating the normalized density $p_t=d\nu_{h_t}/d\nu$ on this compact segment gives
$$
          \partial_t p_t=(X-\mathbb E_{h_t}X)p_t .
$$
The derivatives are bounded, so by the fundamental theorem of calculus, integration and (1),
$$
 \begin{split}
    \|\nu_h-\nu_{h'}\|_{\rm TV}
       &=\frac12\int |p_d-p_0|\,d\nu\\
       &\le\frac12\int_0^d\mathbb E_{h_t}|X-\mathbb E_{h_t}X|\,dt\\
       &\le\frac{\mu}{2}\left(d-\frac{3}{625}
                               \int_0^d(h\cdot l+t)^2\,dt\right).
 \end{split}
$$
The last integral is $d(h\cdot l+d/2)^2+d^3/12$, proving (2). The zero-length case is immediate. At the origin the derivative is $X$ in $L^1(\nu)$, giving the asserted optimal linear coefficient.

## 5. Rational bounds for the constants

Set $q=R^2=441/400<10/9$ since $3969<4000$. In the following series, the geometric tails use upper bounds on the ratios of successive terms beginning with the first retained tail term.

* For (4), $e^{q/8}\le(1-5/36)^{-1}=36/31<5/4$.
* For (5), monotonicity of the positive series and the ratios $q/20$ and $q/30$ yield
$$
 \begin{split}
    \frac{\sinh R}{R}
        &\le 1+\frac{q/6}{1-q/20}
        \le 1+\frac{10}{51}=\frac{61}{51}<\frac65 ,\\
    \frac{\cosh R-1}{q}
        &\le\frac12+\frac{q/24}{1-q/30}
        \le\frac12+\frac5{104}=\frac{57}{104}<\frac{11}{20}.
 \end{split}
$$
The lower quadratic bound for $\cosh t-1$ is the first term of the series.
* For (6), $\sinh b/b\le e^{b^2/6}$ coefficient by coefficient, since $(2j+1)!\ge6^j j!$ for $j\ge0$. The induction uses $(2j+3)(2j+2)\ge6(j+1)$. Also
$$
          e^{q/4}
            \le 1+\frac5{18}
                    +\frac{(5/18)^2}{2(1-5/54)}
             =\frac{2329}{1764}<\frac43 .
$$
* For (3), $3(2R)^2<2500$, so $d-d^3/2500$ is increasing on $[0,2R]$. The inequality $\pi<22/7$ follows by polynomial division from $\int_0^1 x^4(1-x)^4/(1+x^2)\,dx=22/7-\pi>0$. Consequently $6(3\pi/56)<99/98<21/20$. At $\beta=3\pi/56$ the linear term of $14c(\beta)$ is exactly one and the quadratic correction factor is strictly smaller than one.
