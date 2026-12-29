# No genuine denominators in two families of period coordinates

Let $\mathcal P$ be the ring of ordinary effective Kontsevich–Zagier periods inside $\mathbb C$. We work in the ring itself, before inverting $\pi$. Denote the field of algebraic numbers by $K=\overline{\mathbb Q}$.

## Criterion

Let $v=(\pi,z_1,\ldots,z_m)$ be one of the families below. For $P,Q\in K[X_0,\ldots,X_m]$ and $Q(v)\ne0$ we have

$$
  \frac{P(v)}{Q(v)}\in\mathcal P
  \quad\Longleftrightarrow\quad
  Q\ \text{divides}\ P\ \text{in}\ K[X_0,\ldots,X_m].
$$

The polynomial pair can have common factors. Equivalently the intersection of the field $K(v)$ with the ring $\mathcal P$ is exactly $K[v]$.

* [dirichlet_quotient](CMRelative/Dirichlet.lean) uses any finite family of distinct primitive noncritical Dirichlet coordinates. An index consists of an integer $k\ge2$ and a primitive character $\chi$ with $\chi(-1)=(-1)^{k-1}$, including the trivial character of conductor one in odd weight. The coordinate is $L(k,\chi)$.
* [disk_quotient](CMRelative/Disk.lean) uses a fixed algebraic $z$ in the closed unit disk at finitely many distinct integer weights $k\ge2$. Retain any weights outside [the exceptional predicate](DiskTower/Classification.lean). At zero every weight is excluded. At $1,-1$ exclude even weights. At the four remaining exceptional dilogarithm arguments exclude weight two. The coordinate is the convergent series $\operatorname{Li}_k(z)$.
* [family_quotient](CMRelative/Disk.lean) uses an arbitrary finite list of distinct pairs $(z_i,k_i)$ drawn from a multiplicatively independent family of nonzero algebraic points of the closed unit disk. Weights at least four are allowed, and weight three is allowed when $z_i$ lies outside the dilogarithm exceptional set. The index condition is on pairs, so several weights can occur at the same point.

For example, taking two trivial-character coordinates gives

$$
 \frac{\zeta(3)}{\zeta(5)}\notin\mathcal P,\qquad
 \frac{\zeta(3)^2+\pi}{1+\zeta(5)^2}\notin\mathcal P.
$$

These are direct consequences of the criterion. Their denominators are nonzero by positivity and the indicated formal divisibilities fail. The examples are not separate named Lean targets. All the displayed quotients belong to the fraction field of effective periods.

## Step 1. Specialization at an arbitrary complex parameter

On a geometric system with comparison matrix $M$, represent a number by a regular function in the entries of the comparison matrix and its inverse, with algebraic coefficients. Fix a field automorphism $\sigma$ of $\mathbb C$ and the $\sigma$-conjugate of the first Hodge cocharacter. The orbit parameter belongs to $\mathbb C^\times$. A representative whose restriction is a polynomial in the parameter also has a well-defined specialization at zero.

[Transport](CMRelative/Transport.lean) proves three facts.

1. Every effective period has such a polynomial restriction. This uses the [genericity and degree statements](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MumfordTate/KZ/DegreeDefs.lean) supplied by the period library.
2. If two representatives have the same original value, they have the same specialization, including at zero. Combine their systems by direct sum and apply genericity to get equality along the cocharacter at every nonzero parameter. Polynomial identity gives equality at the remaining point.
3. Addition, multiplication and evaluation of a polynomial with algebraic coefficients commute with specialization. For each pair one uses a direct sum again. These operations fix the algebraic constants.

In particular, if $y/x$ is effective and $x\ne0$, then every such specialization that sends $x$ to zero must also send $y$ to zero. The proof only transports the multiplication relation $(y/x)x=y$. It never divides by a zero specialization.

## Step 2. The affine transformation

Let $\tau=2\pi i$. Fix $\sigma$ acting trivially on $K$ and $\pi$. Consider the triangular two-step comparison matrix

$$
 M=\begin{pmatrix}\tau^k & z \\ 0&1\end{pmatrix}.
$$

On the twisted orbit it becomes

$$
 M\,\sigma(M)^{-1}
 \begin{pmatrix}t^k&0\\0&1\end{pmatrix}\sigma(M).
$$

Its upper-right entry is $z+(t^k-1)\sigma(z)$. The Tate line takes $\pi$ to $t\pi$. The calculation in [Affine](CMRelative/Affine.lean) applies to polylogarithms at roots of unity. Finite additive Fourier inversion and the character sums give the same transformation for $L(k,\chi)$, because every coefficient in these sums is algebraic. The relative independence theorem used here is [primitive_values](CMRelative/Primitive.lean).

For a general endpoint $\xi$ also require that $\sigma$ fixes $\log \xi$. In the standard polylogarithm matrix the only column that can then change under $\sigma$ is the zeroth. If $v$ is that column and $e_0$ is the first standard vector, then

$$
 M\sigma(M)^{-1}=I+(v-\sigma(v))e_0^{\mathsf T}.
$$

The zeroth row of $M$ and of its inverse is $e_0^{\mathsf T}$. This gives exactly the same affine transformation in each row of weight $k$, even if the lower polylogarithms move. [Standard](CMRelative/Standard.lean) verifies this matrix calculation. The simultaneous independence needed in this case comes from [DiskTower.Joint](DiskTower/Joint.lean). The [effective-period proof](CMRelative/ClosedIntegral.lean) integrates $z/(1-z\prod_j x_j)$ on the unit cube. It works for all algebraic $|z|\le1$ and $k\ge2$, using summable integrated norms and equality off the exceptional faces.

## Step 3. Every algebraic target is reached

The key point is the coefficient field of algebraic independence. Take a field $B\subseteq\mathbb C$ containing $K$ and $\pi$, and, for general polylogarithms, the logarithms of the chosen arguments. Suppose $z_i$ are algebraically independent over $B$ and the affine calculation holds for every automorphism fixing $B$. Given arbitrary $a_0,\ldots,a_m\in K$ choose

$$
 t=a_0/\pi,\qquad
 u_i=\frac{a_i-z_i}{t^{k_i}-1}.
$$

Transcendence of $\pi$ gives $t^{k_i}\ne1$ for all $i$. Therefore the $u_i$ remain algebraically independent over $B$ by invertible affine change of coordinates. There exists an automorphism of $\mathbb C$ over $B$ sending $z_i$ to $u_i$. Under this choice the orbit takes every coordinate to the prescribed target. When $a_0=0$ we use the polynomial specialization at zero from Step 1. See [Points](CMRelative/Points.lean).

## Step 4. Recovering all multiplicities

Cancel a greatest common divisor of $P,Q$ and call the reduced pair $A,B'$. The reduced denominator still has nonzero value. If the quotient is effective, Steps 1–3 imply that $A$ vanishes at every algebraic zero of $B'$. Hilbert's Nullstellensatz gives $B'\mid A^r$ for some $r\ge0$. Coprimality forces $B'$ to be a unit. Thus $Q\mid P$, including repeated denominator factors. The converse follows from ring closure. See [Eliminate](CMRelative/Eliminate.lean).

## Context

The obstruction uses the OpenAI library's period-orbit degree bound and its path comparisons. The two-step calculation is related to [OpenAI's cyclotomic velocities](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Velocity.lean). We retain the full polynomial orbit, allowing degeneration at zero, and combine it with the algebraic zero-locus argument. The earlier [non-period paper of Goel](https://hexagonmath.org/pdf/2612.01765v2) treats $\pi$ and fields involving cuspidal modular periods. [Goel's work on Dirichlet coordinates](https://hexagonmath.org/pdf/2612.01631v1#page=3) and the [relative Hurwitz analysis](RELATIVE-HURWITZ.md) provide additional context. These statements concern rational expressions in specified coordinates. General algebraic extensions, arbitrary nested elementary compositions and arbitrary unrelated period coordinates are beyond the criterion. No priority claim is made.
