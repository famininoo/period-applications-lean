# Automorphisms of the period ring preserving Wan degree

The answer to the first question of [Sylvain Julien, MathOverflow 405458](https://mathoverflow.net/questions/405458/automorphisms-of-the-ring-of-periods) is **yes, there are others**.

Let $\mathcal P\subset\mathbb C$ be the effective Kontsevich–Zagier period ring. For any nonzero algebraic complex number $c$ there exists a ring automorphism $\sigma_c$ of $\mathcal P$ fixing all algebraic numbers, preserving the degree of every period, and satisfying

$$
 \sigma_c(\pi)=c\pi .
$$

Taking $c=2$ distinguishes this automorphism from both the identity and complex conjugation. Even if attention is restricted to automorphisms fixing the algebraic numbers pointwise, the orbit of $\pi$ contains every nonzero algebraic multiple of $\pi$. The construction is algebraic and noncanonical. No continuity in the usual topology is claimed. The secondary question about assigning $L$-functions is outside this result.

## Precise degree and the formal statement

Use [Wan's definition, §3](https://arxiv.org/pdf/1102.2273#page=3), with degree zero for zero and absolute values for negative real coordinates. The bound $d$ for a real number means it is zero or its absolute value is the finite volume of a semialgebraic set of positive dimension at most $d$ over the real algebraic numbers. A complex number must meet the bound separately in each real coordinate.

* [Scale.Bounds](Scale/Bounds.lean) defines the sets by polynomial positivity, intersections and complements. It proves that these are exactly the parameter-free semialgebraic sets of the upstream library on finite real coordinate spaces. It handles zero separately.
* [Scale.Main](Scale/Main.lean) proves the assertion with the exact volume degree. [Scale.Answer](Scale/Answer.lean) proves it for all degree bounds, identifies the ambient subring by its exact carrier, and proves the negation of the two-automorphisms assertion. The theorem names are printed in [the signature record](signatures.txt).
* The first question also corresponds to [Left to Solve, mo-405458](https://lefttosolve.com/p/mo-405458) and its [pinned sign-condition statement](https://github.com/lefttosolve2/open-math-agents/blob/3451e84e3a17c2b7c3b3bc53a8be899aac0f2657/statements/mo-405458.lean). The mathematical statement here uses its own definitions and connects the sign-condition version to the concrete integral ring. The formalization uses Lean 4.34.1 and the pinned OpenAI dependencies. This repository makes no claim of a platform-accepted submission.

## Independently translating every prime logarithm

There are continuum many such automorphisms even after fixing $\pi$ and all algebraic numbers pointwise. More precisely, [simultaneous](Scale/Shear.lean) allows an arbitrary sequence $a_p\in\overline{\mathbb Q}$ indexed by primes. With $\tau=2\pi i$ we obtain

$$
 \sigma(\log p)=\log p+a_p\tau
$$

simultaneously for every prime, including sequences with infinite support. Distinct sequences give distinct maps. The countable period ring has at most continuum many set maps. The Lean statement supplies the injection and the precise actions. The cardinality conclusion follows by this count.

For this construction prescribe a rational linear reading $f$ on the Betti velocity entries such that $f(-2)=1$ and $f(-2\log p/\tau)=a_p$. Existence follows from rational linear independence of $\tau$ and the prime logs, which in turn follows by exponentiating a finite relation. These readings may take values in the algebraic numbers. This is sufficient for all the invariant-space arguments.

The two-by-two matrix of the path ending at $1-1/p$ has rows $(1,0)$ and $(\log p,\tau)$. Its weight velocity has second row $(-2\log p/\tau,-2)$. The resulting derivation has $D\tau=\tau$ and $D\log p=a_p\tau$, so $\log p-a_p\tau$ is in the zero eigenspace. Scaling weight one by two doubles $\pi$ and sends $\log p$ to $\log p+a_p\tau$. First apply the inverse of the doubling map constructed with all $a_p=0$. The composition fixes $\pi$ and retains all the prescribed translations. See [Prime](Scale/Prime.lean), [Kummer](Scale/Kummer.lean) and [Shear](Scale/Shear.lean).

## A derivation that stays inside each degree

Let $K=\overline{\mathbb Q}$. Use $S_d$ for the $K$-span of absolutely convergent integrals of semialgebraic functions in at most $d$ variables. The [volume filtration](VOLUME-DEGREE.md) gives $\deg z\le d+1$ exactly when $z\in S_d$. The underlying sets may be unbounded. The union of the $S_d$ equals $\mathcal P$.

The key geometric step is the following, with the construction and source references given in [Geometric velocity](GEOMETRIC-VELOCITY.md). There is a $K$-linear derivation $D$ of $\mathbb C$ with $D\pi=\pi$ such that **each** $x\in S_d$ lies in a finite-dimensional $D$-stable subspace of $S_d$. An invariant space depending on $x$ suffices. Merely knowing that $D$ maps $S_d$ into itself would not suffice for the argument below.

## Scaling the generalized eigenspaces

For $a\in K$ let
$$
 E_a=\bigcup_{j\ge1}\ker(D-a)^j .
$$
The generalized eigenspaces are independent. The finite-dimensional condition and algebraic closedness of $K$ imply that every $x\in S_d$ has a unique finite expansion $x=\sum_a x_a$ with $x_a\in E_a\cap S_d$. In particular the components are intrinsic even though the finite-dimensional space used to find them can vary.

The product rule yields
$$
 (D-a-b)(xy)=((D-a)x)y+x((D-b)y).
$$
Induction on the sum of the nilpotence indices gives $E_aE_b\subseteq E_{a+b}$. Both this rule and the finite-dimensional induction principle are proved in [Scale.Eigen](Scale/Eigen.lean).

Choose a rational linear functional $\ell:K\to\mathbb Q$ with $\ell(1)=1$. Choose a logarithm of $c$, for instance the principal logarithm. Then
$$
 \chi(a)=\exp(\ell(a)\log c)
$$
is an algebraic number, because raising it to the denominator of $\ell(a)$ gives an integer power of $c$. It is nonzero, satisfies $\chi(a+b)=\chi(a)\chi(b)$, and has $\chi(1)=c$. See [Scale.Character](Scale/Character.lean).

Define $\sigma_c(x)=\sum_a\chi(a)x_a$. The product rule for eigenspaces proves multiplicativity. Replacing $a$ by $-a$ in the character gives an inverse. Both maps preserve all the $S_d$. Constants in $K$ belong to $E_0$ and $\pi\in E_1$, giving the required action. [Scale.Action](Scale/Action.lean) proves this for an abstract filtered subalgebra of a field. The auxiliary linear extensions used in the Lean proof have no influence on the resulting automorphism of the period ring.
