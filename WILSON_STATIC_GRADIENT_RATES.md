# Resolvent smoothing using only time-invariant scalar tests

29 December 2026 · Finite proof and conditional application · [Thermal comparison](WILSON_INVARIANT_THERMAL_TESTS.md) · [Inverse calculation](WILSON_PERIODIC_ROW_FREQUENCIES.md) · [Heat propagation](WILSON_HEAT_PROPAGATION.md)

## 1. A finite inequality

Use the finite Wilson ring and time period $m$ of [the orbit estimate](WILSON_STATIC_ORBIT_VARIANCE.md#1-a-finite-statement). Use either of the following nonnegative self-adjoint generators on real or complex scalar functions of the full field, in the original probability measure:
$$
      L=\sum_i L_i,\qquad
 \begin{array}{lll}
  L_i=d_i^*d_i &\text{unit round link gradients}, & b_*=b>0,\\
  L_i=I-P_i &\text{conditional refresh of one link at rate one}, & b_*=1.
 \end{array}
$$
Here $P_i$ integrates out only link $i$ given all the others. Let $f$ be a bounded symmetric reading as there, $|f|\le1$, and $p$ its time profile. The following also holds for any real trigonometric kernel of degree $n$ with Fourier coefficients bounded by one in modulus, $2n<m$. For the symmetry conclusion require an even kernel.

Take $1\le M\le m/8$ an integer and put
$$
                s=1600 b_*M^2/m^2,\quad
                R_s=L(L+s)^{-1}.
$$
For every 1-Lipschitz function $H$ of the profile in its $L^2$ norm,
$$
           \boxed{\displaystyle
             \langle H(p),R_s H(p)\rangle\le\frac{2n+1}{M}.}        \tag{1}
$$
For $H$ invariant under the lattice shifts and time reversal this implies for any $\lambda>0$
$$
 \operatorname{Var}H(p)\ \le\
          \|\mathbf1_{(0,\lambda)}(L)H(p)\|^2
                          +(1+s/\lambda)(2n+1)/M .                  \tag{2}
$$
The spectral weight on the right is entirely in the **time-zero, time-reflection-even, time-center-even, gauge-invariant** space. Simultaneous spatial symmetries imposed on $f$ are also preserved. The generator commutes with these actions, and its kernel consists of constants, by ellipticity and connectedness or by equivalence to product Haar measure for the single-link projections.

## 2. Use four times a grid frequency

For any complex $F$, put $u=(L+s)^{-1}F$, $Q=\langle F,R_s F\rangle$. In particular
$$
             Q=\|Lu\|^2+s\langle u,Lu\rangle .
$$
Use the link midpoint times $a_i$ and form $U_\pm=\sum_i e^{\pm i\theta a_i}L_i u$. As in [the periodic row estimate](WILSON_PERIODIC_ROW_FREQUENCIES.md#2-a-finite-matrix-inequality), at every nonzero grid frequency $\theta\le\pi$,
$$
 \frac{\|U_+\|^2+\|U_-\|^2}{2}\le \|Lu\|^2+
       (1-\cos\theta)b_*(1+\sqrt{1+3\sec^4(\theta/4)})
                                                   \langle u,Lu\rangle.
                                                                    \tag{3}
$$
For gradients the same mixed derivative identity applies to any smooth $u$. One can take smooth $F$ first and use convergence in the graph norm, or approximate the final cut function in $L^2$ and pass in the bounded quadratic form. For the refresh generator use $\Re\langle L_i u,L_j u\rangle\ge0$ on nonincident pairs because the projections commute. On incident pairs bound the negative part by $\sqrt{E_i E_j}$, $E_i=\langle u,L_i u\rangle=\|L_i u\|^2$. The same incidence count gives exactly (3). On both versions of the generator its right side is at most $Q$ when $\theta=8\pi l/m$ with $1\le l\le M$, since $160\pi^2<1600$.

Write $F_k=m^{-1}\sum_j e^{2\pi i k j/m} f_j$ for any integer $k$, using the centered locations of the two cuts at $j\pm m/8$. Use $F=F_k$ above. The two positions have **identical** phase under the modulation since $e^{\pm i\theta m/8}=(-1)^l$. Pairing with $f_j$ kills every $L_i u$ off those two cuts. Hence, with conjugation on the first entry,
$$
            \langle F_{k\pm 4l},U_\pm\rangle=(-1)^l Q.
$$
Cauchy–Schwarz in the direct sum for the two signs and (3) show that
$$
            Q\le(\|F_{k+4l}\|^2+\|F_{k-4l}\|^2)/2.
$$
The result includes $Q=0$. For each sign the frequencies over $1\le l\le M$ are distinct modulo $m$. Average over $l$ and use Parseval with $\sum_{k\bmod m}\|F_k\|^2=\mathbb E|f_0|^2\le1$. We obtain $Q\le1/M$ with no dependence on the number of degrees of freedom in a cut.

## 3. Contract the profile and apply the test

The operator $I-R_s=s(L+s)^{-1}$ is a reversible Markov operator by integrating $e^{-tL}$ against the exponential density of parameter $s$. Thus its Dirichlet cost is half the expected squared change across one pair of this law. Apply the Lipschitz condition before integrating the squared change. Parseval for the profile gives
$$
 \langle H(p),R_sH(p)\rangle
 \ \le\ \sum_{|k|\le n} |\widehat K(k)|^2
                             \langle F_k,R_s F_k\rangle .
$$
This proves (1). For (2) split off the low spectral projection and use $x/(x+s)\ge\lambda/(\lambda+s)$ on the rest of the positive spectrum.

For the [physical application](WILSON_INVARIANT_THERMAL_TESTS.md#1-ordinary-wilson-boxes) take $n=256$, $M=2^{268}$ and $\lambda=s$. These very large fixed integers are used only after choosing a physical shape and taking the mesh sufficiently fine. The last term of (2) is less than $2^{-257}$. Thus a sufficient open test on those shapes is
$$
     \liminf_{\rm mesh}\sup_{f,H}
               \|\mathbf1_{(0,\lambda)}(L) H(p)\|^2\le 2^{-257},
                    \qquad \lambda=1600\,2^{536} b_*/m^2 .        \tag{4}
$$
Here the readings can be confined to [the two lines of explicit statistics](WILSON_INVARIANT_THERMAL_TESTS.md#2-the-readings-needed-inside-the-supremum). Even simpler, the absence of spectrum below the indicated threshold off constants in that symmetry sector would do. For instance divergence of the positive invariant gap times $m^2/b_*$ at large physical sizes, in mesh lower limits uniformly on the specified shapes, would be sufficient.

Neither form of (4) is proved for weakly coupled Wilson lattices by these inequalities. Modes approaching zero in all the indicated symmetries could contribute in (4), even when every other symmetry sector can be omitted. The factors here are explicit so the order of limits and the sector assertion can be tested. They would be prohibitive at accessible lattice sizes.
