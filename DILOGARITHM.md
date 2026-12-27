# The logarithmic dilogarithm at algebraic arguments

Let $L$ be the subfield of $\mathbb C$ generated over $\overline{\mathbb Q}$ by all $w$ for which $\exp(w)$ is algebraic. Every complex branch is allowed. This field contains $\pi$ because $2\pi i$ is a logarithm of 1. Put $g=(\sqrt5-1)/2$.

## Statements

For real algebraic $x\le1$, consider the usual real dilogarithm
$$
\operatorname{Li}_2(x)=
\begin{cases}
-\displaystyle\int_0^{-x}\frac{\log(1+t)}{t}\,dt,&x<0,\\
\displaystyle\sum_{m\ge1}\frac{x^m}{m^2},&0\le x\le1 .
\end{cases}
$$

The following three conditions are equivalent.

1. $\operatorname{Li}_2(x)$ belongs to $L$.
2. $\operatorname{Li}_2(x)$ is algebraic over $L$.
3. $x$ is one of $0,1,-1,1/2,g,1-g,-g,-(1+g)$.

For any complex algebraic $z$ with $|z|\le1$ the series definition gives the corresponding classification with the first seven points on the list. In both theorems, each value outside the list is transcendental even over the compositum of $L$ and the field of all short geometric systems in the OpenAI period library. Here a short system has weights contained in an interval of width two.

The list of eight classical real evaluations appears in Don Zagier, [The Dilogarithm Function](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf#page=4), pp. 6–7. We give a precise interpretation using algebraic extensions of $L$. No assertion is made here about arbitrary iterated logarithms or exponentials, or about values of other transcendental functions. For the [MathOverflow question on the negative half](https://mathoverflow.net/questions/173492/dilogarithm-of-1-2) the conclusion excludes every expression obtained from algebraic numbers and their logarithms by field operations and algebraic extensions. The difference between the signs matters.

## Formal status

The proof uses the period and logarithm results of [OpenAI math, commit 0364b3e0](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15). The uniform reduction has five explicit upstream inputs. The Lean sources for the closed theorems supply them from the named upstream proofs. See the build notes below for the two distinct checks. No independent peer review or priority claim is implied.

## Proof outline

### 1. From a matrix coordinate to transcendence

Write $\tau=2\pi i$, $\ell=\log z$, $A=-\log(1-z)$, $B=\operatorname{Li}_2(z)$. At an argument away from 0 and 1 the standard depth-one period matrix through degree two is
$$
P_z=
\begin{pmatrix}
1&0&0\\
A&\tau&0\\
B&\tau\ell&\tau^2
\end{pmatrix}.
$$
The labels of the rows are $0,1,2$. The geometric construction uses the tangential path with poles 0 and $1/z$. Its general validity here only requires that no pole lie in the interior of the integration segment. This permits evaluating the same matrix at nonreal conjugates outside the unit disk. The third row is identified with the convergent classical series on the closed disk.

For a field derivation $D$ of $\mathbb C$ over $\mathbb Q$, let $V_z(D)=D(P_z)P_z^{-1}$. The geometric weight projection to shift two gives a derivation $E$ whose only possible nonzero entry in this matrix is $(2,0)$, retaining $V_z(D)_{20}$. It annihilates the short field. It also kills $\tau$ and every logarithm of an algebraic number. Indeed, reading the $(1,1)$ and $(2,1)$ entries gives zero derivative of $\tau$ and of $\tau\log w$ for every nonzero algebraic $w$ in the closed disk. Inversion and addition of integral multiples of $\tau$ give every branch. Thus a single nonzero coordinate $V_z(D)_{20}$ suffices for the stated transcendence. This is the direct route in [Axis](Dilog/Axis.lean) and [Compact](Dilog/Compact.lean).

### 2. Two independent tests

The first test uses the logarithms. The upstream logarithmic independence theorem permits realizing a rational linear functional $f$ on logarithms by a derivation of $\mathbb C$. Take $f(\tau)=0$. Its first-shift projection has derivatives
$$
  \ell\longmapsto f(\ell),\qquad
  A\longmapsto f(A),\qquad
  B\longmapsto f(\ell)A.
$$
Commuting two such projections gives the determinant
$f(\ell)h(A)-h(\ell)f(A)$ in degree two. If it always vanishes and $0<z<1$, rational duality and real parts force $\log(1-z)$ to be a positive rational multiple of $\log z$. Equivalently $z^a=(1-z)^b$ for positive integers $a,b$.

The second test uses the other embeddings. At a nonreal conjugate $y$, conjugation applied entrywise to the Betti weight velocity gives the de Rham velocity
$$
 P_y\overline{P_y}^{-1}\operatorname{diag}(0,-2,-4)
 \overline{P_y}P_y^{-1}.
$$
The imaginary part of its $(2,0)$ entry is
$$
8\bigl(\operatorname{Im}B_y-\log|y|\operatorname{Im}A_y\bigr).
$$
This is eight times the Bloch–Wigner quantity. The path comparison for a field automorphism carrying $z$ to $y$ transports this single coordinate back to $z$. See [Matrix](Dilog/Matrix.lean) and [Compact](Dilog/Compact.lean).

Here is the analytic nonvanishing argument used in [Radial](Dilog/Radial.lean) and [Reflection](Dilog/Reflection.lean). Put $w=1/y$, $c=\operatorname{Im} w$, $R=|w|$. Multiply the imaginary parts of the two forward path coefficients by $c$ and call the results $F(t),G(t)$. Both start at zero, with derivatives
$$
  F'(t)=\frac{c^2}{|t-w|^2},\qquad G'(t)=\frac{F(t)}{t}.
$$
They are positive for $0<t<1$, and have positive limiting values at 1. The relevant combination is $H(t)=G(t)+(\log R-\log t)F(t)$. If $R\ge1$ its limit at 1 is positive. For $R<1$, differentiation shows $H(t)-H(R^2/t)$ is constant for $R^2<t<1$. The substitution is an involution, so the constant is zero. The limit at 1 is $H(R^2)>0$. This proves nonvanishing without restricting the size of the conjugate.

### 3. The arithmetic exception

It remains to classify $x^a=(1-x)^b$ with $0<x<1$ and all conjugates real. Equal exponents give $x=1/2$. Replacing $x$ by $1-x$ lets us assume $a>b$. The monic integer equation shows that $x$ and $1-x$ are algebraic integer units. There is a unique positive real root. There is at most one negative real root, since for $u>0$
$$
 u^{a-b}\left(\frac{u}{1+u}\right)^b
$$
is strictly increasing. If all automorphisms fixed $x$, it would be a rational integer unit, which is impossible. Its two conjugates are therefore $x$ and a negative $y$. The products $xy$ and $(1-x)(1-y)$ are fixed rational integer units. Their signs give $-1$ and $1$, respectively. Consequently $x+y=-1$, so $x^2+x=1$. The positive root is $g$. See [Units](Dilog/Units.lean), [Roots](Dilog/Roots.lean), and [Relation](Dilog/Relation.lean).

### 4. Exact identities and the negative axis

The series, its derivative, Euler reflection, Landen substitution and duplication are proved in [Series](Dilog/Series.lean) and [Identities](Dilog/Identities.lean). At $g$, the identities link $g,1-g=g^2,-g$ through an invertible rational system. This proves membership in $L$ at the listed arguments. For every positive $t$, the integral computation in [Extension](Dilog/Extension.lean) gives
$$
 \operatorname{Li}_2(-t)=-\operatorname{Li}_2\!\left(\frac{t}{1+t}\right)
 -\frac{\log^2(1+t)}{2}.
$$
It maps the three interior positive exceptions to the three negative ones. The endpoint 1 uses the Basel sum. The integral definition agrees with the power series wherever both apply, including the endpoint $-1$ by the corresponding identity.

## Prior work

The argument uses the upstream comparison and weight-projection theorems. For related recent work on mixed Tate periods and dilogarithms, see Dave Goel's [Catalan's Constant and Its Cousins Are Transcendental](https://hexagonmath.org/pdf/2612.01631v1). Adam Henriksson's [conditional draft of 18 December 2026](https://doi.org/10.5281/zenodo.25391680) discusses ranks at fixed algebraic arguments and in particular gives conditional rank formulas for reciprocal integer arguments. His [preprint of 25 December 2026](https://hexagonmath.org/pdf/2612.07714v1) addresses single-valued polylogarithms and independence at the points $\pm i/p$. These antecedents are relevant to the period methods and special cases. We developed the Lean arguments here separately.

## Verification entry points

The closed-disk and real-axis statements can be read without the internal system definitions in [Dilog.Final](Dilog/Final.lean) and [Dilog.RealFinal](Dilog/RealFinal.lean), under the names `classification_explicit` and `eight_explicit` in namespace `Dilogarithm`. The negative-half corollary uses the exact real series with argument $-1/2$.

The two files take their five inputs from `PeriodInputs`, `Proofs.GeometricPeriodFields`, `Proofs.CurvePeriodFoundations` and `Proofs.ExponentialAndLogarithmIndependence`. See the [build guide](README.md) for the scope of the checks.
