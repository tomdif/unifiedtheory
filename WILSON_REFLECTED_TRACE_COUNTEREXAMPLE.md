# A reflected trace can be smaller than the vacuum term

28 December 2026 · Exact counterexample · [Split positive transfer](WILSON_REFLECTION_MATRICES.md) · [Weaker sufficient test](WILSON_SINGLE_KLEIN_CLOSING.md)

## 1. A five-symbol model

In $\mathbb R^5$ take the orthonormal basis $a,b,c_0,c_1,c_2$ with subscripts read modulo three. For $i=0,1,2$ let
$$
   M_i=[\,x a+y c_i,\quad x b+y c_{i+1},\quad z(c_i+c_{i+1})\,],
   \quad L_i=M_i M_i^t+e(I+\mathbf1\mathbf1^t).
$$
Here $\mathbf1$ is the vector of five ones. Use
$$
        T=\sum_{i=0}^2 L_i\otimes L_i,\qquad R(v\otimes w)=w\otimes v.
$$
All $L_i$ are real symmetric positive semidefinite and entrywise nonnegative when $x,y,z,e\ge0$. The same holds for $T$, it commutes with $R$, and on matrices it acts by three congruences. At $e>0$ all these matrices are positive definite with strictly positive entries.

Let $\lambda$ be the top eigenvalue. For each of
$$
           (x,y,z,e)=(3,2,2,0),\ (300,200,200,1),\ (700,500,300,1)
$$
one has
$$
  0<\operatorname{Tr}(R T^8)
             <0.969\,\lambda^8\le0.969\sqrt{\operatorname{Tr}T^{16}}.
$$
Thus the loss is present with a unique positive Perron vector and a positive spectrum. Taking tensor powers with the simultaneous exchange makes the ratios tend to zero. The consistent reshuffle grouping all first arms and all second arms leaves a sum of congruences with positive kernels.

## 2. Exact test

Use $A=T^8$, the vector $w=A\mathbf1_{25}$ and the integers
$$
       U=\operatorname{Tr}(RA),\quad V=\operatorname{Tr}(A^2),\quad
       p=w^t w,\quad r=w^t A w .
$$
Test $0<1000\,Up<969\,r$ and $1000^2 U^2<969^2 V$. The first suffices by the Rayleigh quotient. In the first case
$$
       U=8817199430079721971906,\qquad
       V=83494880989784410481530386823769385309234948.
$$
[Integer replay](scripts/wilson_klein_counterexample_checks.py) · [Full record](data/wilson_klein_counterexample_checks.json). Run the script with Python and NumPy, without arguments. Its array entries are arbitrary-precision Python integers in the matrix calculation.

These are positive finite transfers. No Wilson representation or spatial locality is claimed. Tensor amplification also increases the earlier thermal trace. It therefore leaves open a lower bound that pays for the earlier log trace, or the very small [single closing](WILSON_SINGLE_KLEIN_CLOSING.md) used in the rectangular comparison.
