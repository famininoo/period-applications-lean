# A locally finite derivation preserving each volume level

Let $\mathcal P$ be the ring of effective Kontsevich–Zagier periods, $K=\overline{\mathbb Q}$ and $S_d$ the $K$-linear span of absolutely convergent integrals of semialgebraic functions in at most $d$ real variables, all defined over the real algebraic numbers. By the [volume filtration](CMRelative/ComplexVolume.lean), $z\in S_d$ is equivalent to representing both $|\Re z|$ and $|\Im z|$ as volumes in dimension $d+1$. The representatives may be taken compact. The [union of these spaces](CMAuto/Main.lean) equals $\mathcal P$, using the ordinary ring description in one direction and the signed subgraph construction in the other.

The [geometric derivation theorem](CMAuto/Main.lean) supplies a single field derivation $D\colon\mathbb C\to\mathbb C$ such that

$$
 D\pi=\pi,\qquad
 \forall d\ \forall x\in S_d\ \exists V\subseteq S_d,\qquad
 x\in V,\quad \dim_K V<\infty,\quad D(V)\subseteq V.
$$

Every field derivation here is $\mathbb Q$-linear and kills $K$. We explain the two ingredients which ensure both finite dimensionality and the bound on the integration dimension.

## Rational Betti velocities

Write $P$ for a comparison matrix of a geometric system. Choose a $\mathbb Q$-linear functional $\lambda:\mathbb C\to\mathbb Q$ with $\lambda(-2)=1$. Such a functional exists by linear extension from the line spanned by $-2$. Invoke the [simultaneous velocity theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Groups/Velocity/Weight.lean) for the infinitesimal Hodge weight action, applying $\lambda$ entrywise. This gives one derivation with

$$
 B=P^{-1}D(P)\in M_n(\mathbb Q)
$$

on every geometric system. On the Tate line the infinitesimal action is $-2$. Hence $D(2\pi i)=2\pi i$ and $D\pi=\pi$. Differentiating the inverse matrix identity gives $D(P^{-1})=-BP^{-1}$. Consequently the span over $K$ of the entries of any one inverse period matrix is finite-dimensional and $D$-stable. See [Velocity](CMAuto/Velocity.lean).

## Retaining the dimension budget

By [semialgebraic capture](CMRelative/SACost.lean), each $d$-variable semialgebraic integral is a rational linear combination of entries of inverse comparison matrices of suitable cells. A suitable cell has smooth affine vertices and degrees $-j$ for $0\le j\le d$. To use the entire span of each matrix, we need a converse with the very same dimension bound.

[Entry](CMAuto/Entry.lean) specializes OpenAI's [CellReverse construction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MumfordTate/KZ/CellReverse.lean) to these suitable cells. Their smooth affine condition allows the identity map. The [Nash simplex period formula](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MumfordTate/EffDR/PeriodFormula.lean) expresses each inverse entry as a rational combination of integrals of forms. A generator supported at a vertex of degree $-j$ has simplex dimension $q$ with $-j+q=0$, so $q=j\le d$. The coefficient and derivative expressions in the simplex integrand are semialgebraic. Taking its real and imaginary parts therefore puts the entry in $S_d$.

Finally the collection of elements of $S_d$ contained in some finite-dimensional invariant subspace of $S_d$ is itself a vector space. To see this, take the sum of two finite invariant subspaces. Capture now shows that the collection contains all of $S_d$.

This is the geometric input to the degree-preserving automorphism problem in [MathOverflow 405458](https://mathoverflow.net/questions/405458/automorphisms-of-the-ring-of-periods). The passage from a locally finite derivation to a specific ring automorphism is a separate algebraic step.
