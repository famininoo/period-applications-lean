# Integration variables and volume dimension

## Two different minima

The integral dimension of a real number is the least $d\ge0$ allowing an absolutely convergent rational integral over a semialgebraic subset of $\mathbb R^d$, with real algebraic coefficients. The named predicate in the OpenAI source is `KZ.IsRealPeriodIn`. The space $A_d$ used below is the $\overline{\mathbb Q}$-linear span in $\mathbb C$ of all these integrals of dimensions at most $d$.

For $x\ne0$ real the volume degree is the least $m\ge1$ for which $|x|$ is the Lebesgue measure of a semialgebraic subset of $\mathbb R^m$ of finite volume. The set may be unbounded. This is the convention of [Wan, Definition 3.1](https://arxiv.org/pdf/1102.2273#page=3) with absolute value for negative numbers. See [VolumeIn and IntegralIn](CMRelative/Slice.lean) and [Wan](CMRelative/Positive.lean). The Lean predicate `SA ∅` defines semialgebraicity without real parameters. Algebraic real constants can be specified by a polynomial and an isolating interval. The [semialgebraic API](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Geo/SA/Points.lean) proves the equivalence with the quantifier-free real algebraic coefficient convention.

Here are some consequences.

* **Powers of $\pi$.** For every $n\ge0$, $\pi^n$ has volume degree $n+1$. A compact set realizes the minimum. [viu_sos](CMRelative/Pi.lean) is a Lean proof of [Viu-Sos, Conjecture IV.1.2, thesis p. 70](https://theses.fr/2015PAUU3022.pdf#page=102). In particular, $\pi^2$ answers [Wan's Problem 1](https://arxiv.org/pdf/1102.2273#page=5).
* **Multiple zeta values.** Use the increasing convention $\zeta(s_1,\ldots,s_r)=\sum_{1\le m_1<\cdots<m_r}\prod_i m_i^{-s_i}$, positive indices with $s_r\ge2$. Its minimum integral dimension equals the weight $w=\sum_i s_i$. Its volume degree is $w+1$. The empty list gives 1 with dimensions 0 and 1 respectively. Every nonzero element of the algebraic linear span of multiple zeta values of weight $w$ lies in $A_d$ precisely for $d\ge w$. See [exact_mzv, exact_mzv_space](CMRelative/Multiple.lean) and [wan_mzv](CMRelative/Wan.lean).
* **Mixed products.** Multiply any finite collection of such multiple zeta values and any Hurwitz values $\zeta(k,a/q)$ with $k\ge2$, $1\le a\le q$. The same two formulas hold with $w$ the sum of all weights, including multiplicities. [wan_mixed](CMRelative/Wan.lean) includes a stronger lower bound. Algebraic linear combinations of absolutely convergent integrals of arbitrary semialgebraic functions in fewer than $w$ variables cannot equal this product.

For example, $\zeta(2,3)\zeta(4,1/3)$ in the increasing convention has weight 9. One rational integral needs 9 variables, and the least dimension of a semialgebraic set realizing it as a volume is 10. The direct zeta upper bounds use possibly unbounded subgraphs. The general compactification theorem below gives compact representatives in the same dimension. [exact_mixed](CMRelative/Mixed.lean) adds products of arbitrary powers of $\operatorname{Li}_k(t)$ for $k\ge1$ and real algebraic $0<|t|<1$. Both signs are allowed. Each power contributes its weight times its exponent. Every nonempty product of these factors has integral dimension $w$ and its absolute value has minimum volume dimension $w+1$, attained by a compact set. Repetitions are allowed.

## A lower bound which survives slicing

The [weight argument](CMRelative/Weight.lean) uses a geometric inverse comparison torsor with a regular function $p$. At the comparison point its value is $z$. Along the identity Hodge cocharacter its value is $t^wz$. Direct sums of systems combine the polynomial representatives. At a fixed weight the numbers thus obtained form a vector space over the algebraic numbers, and multiplication adds weights.

The [upstream degree theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MumfordTate/KZ/DegreeDefs.lean) bounds the degree of the restriction of $p$ by $d$ whenever $z\in A_d$. The restriction has degree exactly $w$ if $z\ne0$. More generally, for a finite sum of weighted terms the restriction polynomial has coefficient $\sum_{i:w_i=w} z_i$ at $t^w$. [Spectrum](CMRelative/Spectrum.lean) proves that every such coefficient above $d$ must vanish.

Slicing a volume yields a semialgebraic function which may involve algebraic roots. We need the same obstruction for these functions without adding another variable. The key in [SACost](CMRelative/SACost.lean) is to use OpenAI's [rectilinearization](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MumfordTate/KZ/CertIntegral.lean) directly on an absolutely integrable semialgebraic function. It already accepts this input. The resulting simplices retain dimension $d$. Their suitable cells have Hodge filtration supported in $[0,d]$, so the same restriction-degree bound follows. This step adapts [SimplexPeriod](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MumfordTate/KZ/SimplexPeriod.lean) and [DegreeProof](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MumfordTate/KZ/DegreeProof.lean).

For a semialgebraic set $S\subset\mathbb R^{d+1}$, let $S_x$ be its vertical fiber. We prove that $x\mapsto\operatorname{length}(S_x)$ is semialgebraic, using the value zero at any infinite fiber, which agrees with Lean's real-valued measure. The proof works for arbitrary unbounded sets.

1. [Vertical](CMRelative/Vertical.lean) applies quantifier elimination to the membership predicate and specializes its sign tests to the vertical variable. Only nonzero specialized polynomials contribute frontier points. The sum of the original degrees bounds the number of these points uniformly in $x$.
2. [Cuts](CMRelative/Cuts.lean) expresses finite length by a fixed first-order formula using the bound. Off the frontier the membership predicate is constant on each interval. The exterior rays must be empty for a fiber of finite measure. Removing the first gap and ignoring its endpoints decreases the number of remaining cuts. Conversely, each certificate proves finite measure and gives its exact value. Fibers with no certificate have infinite measure.
3. [Slice](CMRelative/Slice.lean) applies Fubini to the indicator of $S$ when its volume is finite. Its integral equals the integral of this semialgebraic length function of $d$ variables. The degree bound forces $w\le d$ when the volume is nonzero of weight $w$. Conversely, any nonnegative integrable semialgebraic function produces its volume by taking the region below the graph, adding one variable.

## Sharp upper bounds

For $\pi^n$ take the height $\prod_{i=1}^n4/(1+x_i^2)$ over $[0,1]^n$. Fubini and the arctangent integral give the asserted volume. The closed subgraph is compact and the boundary graphs have measure zero. The graded representative for $2\pi i$ is the Tate line. See [Compact](CMRelative/Compact.lean) and [Pi](CMRelative/Pi.lean).

For a Hurwitz value let $Y=x_1\cdots x_k$. The integral over $[0,1]^k$ of $q^kY^{a-1}/(1-Y^q)$ is $\zeta(k,a/q)$. Absolute convergence follows by integrating the nonnegative geometric series and using the convergent $k$-series. The corner singularity does not affect the integral. See [Hypercube](CMRelative/Hypercube.lean) and [Box](CMRelative/Box.lean). The homogeneous period representative comes from the finite additive Fourier expansion into polylogarithms at roots of unity. [Test](CMRelative/Test.lean) combines the weight lower bound with the [character normal form](RELATIVE-HURWITZ.md). It gives the exact least $d$ for membership of a finite algebraic linear combination of products in $A_d$, by testing each weight above $d$ for a formal polynomial identity. This accommodates cancellations between products, including repeated levels.

For a multiple zeta value divide the $w$ coordinates into consecutive blocks of sizes $s_i$. Let $Y_i$ be the product over block $i$. The rational cube integrand, now indexing the blocks from 1, is

$$
 \frac{\prod_{i=1}^r Y_i^{i-1}}
 {\prod_{j=1}^r(1-\prod_{i\ge j}Y_i)}.
$$

Writing $m_i=i+\sum_{j\le i}b_j$ parametrizes all strictly increasing positive sequences by independent nonnegative gaps. Expanding the geometric factors gives $\prod_iY_i^{m_i-1}$. Its integral is $\prod_i m_i^{-s_i}$. The proof uses the admissible-series convergence theorem and equality on the open cube to handle boundary singularities. See [Gaps](CMRelative/Gaps.lean), [Blocks](CMRelative/Blocks.lean), and [Nested](CMRelative/Nested.lean). [MZVGrade](CMRelative/MZVGrade.lean) takes the regularized associator coordinate with word length $w$, identifies it with this same series by the upstream Hoffman realization theorem, and applies the degree obstruction.

## From signed integrals to compact volumes

The following equivalence applies to every real number $x$ and every $d\ge0$.

* $x$ is the integral over $\mathbb R^d$ of an absolutely integrable semialgebraic function.
* $|x|$ is the volume of a finite-volume semialgebraic set in $\mathbb R^{d+1}$.
* $|x|$ is the volume of a compact semialgebraic set in $\mathbb R^{d+1}$.

The reverse direction is the slicing theorem. The proof of the forward direction is [signed_iff](CMRelative/Signed.lean). First [Regular](CMRelative/Regular.lean) applies rectilinearization. We obtain a finite sum of unit-cube integrals, each with a semialgebraic integrand continuous on the closed cube. Their sum $f$ is also continuous on the cube. It is semialgebraic relative to the original algebraic coefficient field. The signed integral can be positive even though $f$ takes negative values.

Suppose $\int f=v>0$. In any coordinate apply the operation

$$
 (A_if)(x)=\tfrac12 f(x_1,\ldots,x_i/2,\ldots,x_d)
             +\tfrac12 f(x_1,\ldots,(x_i+1)/2,\ldots,x_d).
$$

[Halve](CMRelative/Halve.lean) proves that this preserves the integral by Fubini. [Flatten](CMRelative/Flatten.lean) uses a uniform continuity bound at tolerance $v/2$. An averaging doubles the admissible distance in the chosen coordinate while leaving the other coordinate bounds unchanged. After finitely many operations every pair of points on the cube is within the new coordinate bounds. The new function $g$ still has integral $v$ and satisfies $g(x)\le g(y)+v/2$ everywhere. Integration in $x$ gives $g(y)\ge v/2$. All we have used of $v$ in constructing $g$ is the existence of a suitable number of iterations. Neither $v$ nor a transcendental approximation parameter appears in a defining inequality. The compact closed subgraph gives the required volume. The cases of negative and zero integrals follow by changing sign or using the empty set.

For a complex number, requiring that both coordinates can be represented in absolute value in dimension $d+1$ is equivalent to membership in the $\overline{\mathbb Q}$-linear span of semialgebraic integrals in at most $d$ variables. See [volume_filtration](CMRelative/ComplexVolume.lean). In particular, if the coordinates of two numbers are representable in volume dimensions $a,b\ge1$, their product is representable in dimension $a+b-1$.

## Wan's remaining questions

[Wan's Problems 2 and 3](https://arxiv.org/pdf/1102.2273#page=5) concern a product of two transcendental periods and the form of periods of degree two.

* [wan_problem_two](CMRelative/Units.lean) excludes degrees zero and one for the product. In fact a single transcendental factor suffices if the other effective period is nonzero. A nonzero algebraic product would be a unit of the period ring, forcing its factors to be algebraic by [OpenAI's units theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MumfordTate/KZ/Units.lean). The contribution here is the formal link to geometric degree, including the one-dimensional slicing result. The transcendence implication is a corollary of the cited unit theorem.
* [wan_two_roof](CMRelative/Regular.lean) gives one precise characterization. A real number $x$ has volume degree two exactly when it is transcendental and $|x|$ is the integral from 0 to 1 of one continuous nonnegative semialgebraic function satisfying a nonzero polynomial equation over the integers. The formal input coordinate is the one-dimensional space $\mathbb R^{\{0\}}$. [complex_wan_two](CMRelative/ComplexVolume.lean) requires transcendence of the complex number and such a representation for the absolute value of each coordinate. In [Small](CMRelative/Small.lean) the polynomial is obtained by multiplying the nonzero members of a finite set of algebraicity tests. The semialgebraic selection requirement matters since a polynomial alone need not specify a branch. The characterization does not assert an algorithm for deciding the degree of arbitrary real inputs or a reduction to logarithms and inverse trigonometric functions.

## Prior work and limits

The degree question for MZVs was also raised in [MathOverflow 383593](https://mathoverflow.net/questions/383593/can-one-define-a-degree-of-a-period). The powers-of-$\pi$ formula, the corresponding instance of Wan's Problem 1, and a period-orbit approach were already given by [twinheterodox, Theorem 1.1](https://hexagonmath.org/pdf/2612.01747v1#page=2) and [Goel, Corollary 4.4](https://hexagonmath.org/pdf/2612.01765v2). Viu-Sos's [semi-canonical reduction](https://arxiv.org/abs/1509.01097) addresses compact upper bounds more generally. The results above record the exact statements and constructions checked in Lean here. They make no priority claim. They do not settle the separate noncritical cusp-form volume problem for the Ramanujan $\Delta$ function.
