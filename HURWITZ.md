# Descent of Hurwitz zeta products over independent coefficient fields

This note explains the Lean reduction to geometric grading and path comparison. See [the build guide](README.md) for the source pin and verification status. The selected build uses [CM.Selected](CM/Selected.lean), with the same three geometric inputs throughout.

## Statements

For $q\ge 1$ write $U_q=(\mathbb Z/q\mathbb Z)^\times$. At weight $k\ge2$ let $Z_k(a,q)$ denote the Hurwitz value $\zeta(k,a/q)$ at a reduced argument $1\le a\le q$.

Take finitely many nonempty blocks. A block $j$ has positive moduli $q_{ji}$ pairwise coprime within that block, orders $k_{ji}\ge2$, and a number field $K_j\subset\mathbb C$. Suppose $\Phi_{\prod_i q_{ji}}$ is irreducible over $K_j$, and that the totals $w_j=\sum_i k_{ji}$ are distinct. Then every nontrivial sum
$$
 \sum_j \sum_{a\in\prod_i U_{q_{ji}}}
   c_{j,a}\prod_i Z_{k_{ji}}(a_i,q_{ji}),\qquad c_{j,a}\in K_j
$$
is transcendental over $\mathbb Q$. Moduli and coefficient fields in different blocks can overlap. A block can contain just one factor. In this case the hypothesis also holds when $K_j\cap\mathbb Q(\zeta_{q_j})=\mathbb Q$.

It follows for one block that its products and $1$ are linearly independent over the coefficient field. The polygamma form substitutes $\psi^{(m)}(x)$ with $m\ge1$, taking $k=m+1$. The result permits $q_i=2$. It implies [Hamahata's Conjecture 5.2](https://www.jstage.jst.go.jp/article/kyushujm/74/2/74_429/_pdf/-char/en#page=10), for which $q_i>2$. Taking a single factor gives the strong Chowla–Milnor assertion and its number-field version. The uniform proof of the rational statements is [CM.Direct](CM/Direct.lean).

## Proof

### Fourier expansion

Use the normalized residue series
$$
 R_k(a,q)=\sum_{n>0,\ n\equiv a\bmod q} n^{-k}
 =q^{-k} Z_k(a,q).
$$
At the zero residue the Hurwitz argument is read as $1$. For $\zeta_q=\exp(2\pi i/q)$, additive Fourier inversion gives
$$
 R_k(a,q)=\frac1q\sum_{b\bmod q}\zeta_q^{ab}\operatorname{Li}_k(\zeta_q^{-b}).
$$
Absolute convergence holds for all orders under consideration. In Lean the finite inversion comes from Mathlib's discrete Fourier transform for periodic $L$-series. Each exponential zeta series at weight $k$ agrees with a radial polylogarithm series. The path construction realizes it as a rational Betti coordinate of a geometric triangular period matrix of degree $k$.

### Transport

Tensor products add degrees and multiply coordinates. For a relation among such coordinates with algebraic coefficients and algebraic total, the coefficient transport theorem in the companion polylogarithm library isolates every nonzero degree and applies a chosen automorphism to the coefficients in that degree. The analytic period values remain fixed in this transformed relation. The algebraic total can be absorbed in degree zero.

Fix a block. Irreducibility over $K_j$ permits any invertible power on a primitive root of unity of order $\prod_i q_{ji}$, by an automorphism of $\mathbb C$ fixing $K_j$. The Chinese remainder theorem supplies power residues $u_i$ independently. In the Fourier expansion this replaces $R_{k_i}(a_i,q_i)$ by $R_{k_i}(a_i u_i,q_i)$, with no change to any $c_{j,a}$. Since no other block has the same degree, every such translate of the chosen block must vanish.

### Inversion of the translations

For one modulus the matrix with entries $R_k(au,q)$, indexed by $a,u\in U_q$, has trivial kernel. Apply a Dirichlet character to the purported translation relation and sum over the units. The transformed coefficient is multiplied by the nonzero character series at $k$, by nonvanishing in the half-plane of absolute convergence. Character orthogonality gives the vanishing of each original coefficient.

For several moduli take a dual row of each square matrix giving the delta function at a prescribed argument. Their product is the delta function of the full tuple, by the finite product-of-sums formula. Thus all coefficients in the chosen block vanish. This is [CM.ProductLinear](CM/ProductLinear.lean). Applying the argument successively to each total degree proves the theorem in [CM.Varying](CM/Varying.lean).

### Matching the polygamma formulation

The logarithmic derivative $\psi$ on the positive real axis is increasing by convexity of $\log\Gamma$. Its shift recurrence and the bound
$$
 0\le\psi(N+1)-\psi(N+x)\le 1/N\quad(0<x<1)
$$
give the convergent digamma difference series. Differentiating term by term on a neighborhood bounded away from zero gives
$$
 \psi^{(m)}(x)=(-1)^{m+1}m!\sum_{r\ge0}(r+x)^{-m-1}.
$$
All derivative bounds use summable comparison series. The proof then identifies the derivatives on the positive real axis with the iterated complex derivatives of Mathlib's digamma function. This sequence of arguments in [PsiSeries](CM/PsiSeries.lean), [PsiKernel](CM/PsiKernel.lean) and [PsiComplex](CM/PsiComplex.lean) uses no period conjecture. The product of the factorial factors is a nonzero rational scalar independent of the residue choices. This proves the precise implication needed in [CM.Hamahata](CM/Hamahata.lean).

## Context

The [Artriai project](https://github.com/Artriai/hurwitz-product-rank) reports earlier conditional Lean proofs of the strong Chowla–Milnor and Hamahata statements and a rank theory extending to non-coprime data. Further related work includes [LabmemJiang](https://github.com/LabmemJiang/cyclotomic-periods) and [Destopirow](https://github.com/Destopirow/conditional-chowla-milnor). Here the proof over varying fields uses transport on homogeneous geometric period coordinates followed by finite Fourier inversion. We make no priority claim.
