# A matching family for unrestricted Wilson polynomial evaluation

27 December 2026 · Proof for review · [Upper estimate](WILSON_SPARSE_POLYNOMIAL_COST.md)

## 1. Claim

For any $k\ge d\ge1$ and $b\ge0$, there is a block of $k$ links, a frozen exterior and a degree-$d$ scalar link polynomial with
$$
    \frac{\sup_z|p(z)|^2}{\int |p|^2\rho}
                            \ge [c(1+b)^2 k/d]^d                     \tag{1}
$$
for a numerical $c>0$. This matches the [general upper estimate (1)–(2)](WILSON_SPARSE_POLYNOMIAL_COST.md) up to a fixed factor in the base. It is a statement about the uniform point evaluation inequality. It implies no lower bound on the best comparison cost for a variance, or for gauge-invariant functions of the block.

Choose $k$ spatial links with no two incident on the same plaquette on a sufficiently large torus. Freeze all other links to identity. The conditional law is the product with each quaternion having density proportional to $\exp(6b\,\operatorname{Re}y_i)$. This single exterior suffices for uniform estimates. By continuity one can also obtain arbitrarily close ratios on positive-measure neighborhoods. Put
$$
       u_i=\operatorname{Re}y_i,\qquad
            p(y)=\left(\sum_{i=1}^k (u_i-\mathbb E u_i)\right)^d .
$$
Since $\mathbb E u_i\ge0$ by symmetry and positive tilt, at all $y_i=-1$ the modulus is at least $k^d$.

## 2. Moment bound

For $X_i=(1+b)(u_i-\mathbb E u_i)$ we have
$$
                       \mathbb E e^{c_0|X_i|}\le C_0 .
$$
Indeed for $b\le1$ this is deterministic. For $b\ge1$ the expectation of $\exp(3b(1-u_i))$ is $w(3b)/w(6b)\le2^{3/2}$ by the [one-face integral](WILSON_FACE_LAPLACE_ORDER.md#2-order-of-a-convolution-and-its-use-in-a-trace). Apply Jensen for the centering. Since $X_i$ is centered, Taylor's formula with the exponential remainder gives $\mathbb E e^{t X_i}\le\exp(C t^2)$ for $|t|\le c_0/2$.

For $S=\sum_i X_i$, independence gives $\mathbb E e^{t|S|}\le2e^{C k t^2}$ for $0\le t\le c_0/2$. With $t=c_1\sqrt{d/k}$ in this interval use $|S|^{2d}\le(2d)!\,t^{-2d} e^{t|S|}$. This yields
$$
                \int |p|^2\rho
                      \le(1+b)^{-2d}(C k d)^d .
$$
Combine with the evaluation above to prove (1).

For $d\gg k$ the small-block estimate by the Haar reproducing kernel in [the rotation argument](WILSON_RANDOM_TARGET_ROTATION.md) can be preferable. The example here concerns the opposite range of degrees.
