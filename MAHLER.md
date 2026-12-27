# Explicit Mahler measures and the dimension of period integrals

## The objects

For a nonzero integer polynomial $P$ in $d$ variables let $m(P)$ be the average of $\log|P|$ on the unit torus, with Haar probability measure. Write $L_d$ for the set of these logarithmic measures. The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean#L142) asks whether $L_n\subsetneq L_{n+1}$ for every $n\ge1$. [`Strict/Target.lean`](Strict/Target.lean) contains the standalone definition and proposition, using the original integral API. Adding a dummy variable gives inclusion.

Let $\mathcal P_j$ consist of the values of absolutely integrable rational functions with real algebraic coefficients over semialgebraic domains in $\mathbb R^j$ defined over the real algebraic numbers. The denominator polynomial must be nonzero. Let $\mathcal P$ be the $\overline{\mathbb Q}$-algebra generated in $\mathbb C$ by all these real periods. Distinguish the two fields

$$
B_k=\overline{\mathbb Q}\Big(\pi,\bigcup_{j\le k}\mathcal P_j\Big),
\qquad F_k=\overline{\mathbb Q}(L_k).
$$

The definitions in Lean are `Strict.Motion.base` and `Strict.Motion.mahlerField`. The real numbers are embedded in $\mathbb C$ in the field statements.

## The polynomial family

Take $n\ge1$ and $N\ge2^{n+1}$ integral. Put $Z=\prod_{j=1}^n X_j$ and $T_e=\prod_j X_j^{1+e_j}$ for sign vectors $e\in\{-1,1\}^n$. Set

$$
 A=\prod_e(NZ+T_e),\quad B=\prod_e(NZ-T_e),\quad
 P_{n,N}=A+YB,\quad Q_{n,N}=AB.
$$

Here $Y$ is the new variable. All the polynomials have integer coefficients. On the torus every factor of $A,B$ has modulus at least $N-1$. For $r=1/N$ the exact identity is

$$
2m(P_{n,N})-m(Q_{n,N})=
\frac{2^{2n+1}}{\pi^n}
\sum_{j\ge0}\frac{(-1)^{jn} r^{2j+1}}{(2j+1)^{n+1}}. \tag{1}
$$

This is [`Witness.explicit`](Witness/Main.lean). It uses ordinary analysis and no period conjecture.

To verify it, integrate in $Y$ first. Jensen gives $\log\max(|A|,|B|)$, so the left side equals the torus integral of $|H|$ for $H=\log|A|-\log|B|$. Writing $X_j=e^{i\theta_j}$ and expanding the logarithms gives the uniformly absolutely convergent series

$$
 H=2^{n+1}\sum_{m\ge1,\ m\ {\rm odd}}
 \frac{r^m}{m}\prod_{j=1}^n\cos(m\theta_j).
$$

For odd $m$, shifting by $\pi/2$ in the elementary multiple-angle sine bound gives $|\cos(m\theta)|\le m|\cos\theta|$. Hence the absolute tail is bounded by the absolute first term times

$$
 \sum_{m\ge2}r^{m-1}m^{n-1}\le\sum_{\ell\ge1}4^{-\ell}=1/3.
$$

Here $m\le 2^{m-1}$. This also controls every zero of the leading cosine product. Thus $|H|=H\prod_j\operatorname{sgn}(\cos\theta_j)$. Integrate term by term, using the normalized integral $2\sin(m\pi/2)/(m\pi)$ of $\operatorname{sgn}(\cos\theta)\cos(m\theta)$ for odd $m$, to get (1).

## Why lower-dimensional measures are in the ground field

For every integer $n$-variable polynomial $R$, $n\ge1$, [`Boyd.Low.period_in`](Low/Period.lean) proves

$$
\pi^{n-1}m(R)\in\mathcal P_n.
$$

A specialization to the first variable is a univariate polynomial. Its multiplicative Mahler measure $M$ is semialgebraic as a function of the coefficients for bounded degree. The formal proof quantifies over complete factorizations with a finite disjunction over the possible degrees and permits zero leading scalar for zero sections. The coefficient estimates in [`Low/Integrable.lean`](Low/Integrable.lean) justify integrability before applying Fubini.

Rationally parametrize each of the remaining $n-1$ circles by $x\mapsto -(1+ix)^2/(1+x^2)$. The Jacobian is $1/(\pi(1+x^2))$ for normalized measure. Integrate $dt/t$ over $1\le t\le M$ if $M\ge1$ and over $-1\le t\le -M$ if $0<M<1$. This produces $\log M$ with the correct sign. At $M=0$ take an empty section, matching the totalized logarithm convention. Quantifier elimination converts the resulting single domain to the required form. The factor $\pi^{n-1}$ cancels all normalization constants. In particular $F_n\subseteq B_n$.

## Exact powers of π

Set $\tau=2\pi i$, $c=i^n$, $a=cr$ and $d=n+1$. Write $\Delta_j=\operatorname{Li}_j(a)-\operatorname{Li}_j(-a)$. The right-hand series in (1) is $\Delta_d/(2c)$. Each $\Delta_j/c$ is strictly positive real, either by termwise positivity or by pairing successive terms of a decreasing alternating series.

The period-matrix proof in [`Strict/Conditional.lean`](Strict/Conditional.lean) uses the geometricity and effective-period degree statements supplied by the upstream program. For $z=\pm a$ the standard lower triangular matrices have entries $P_{00}=1$, $P_{i0}=\operatorname{Li}_i(z)$ for $i>0$, and $P_{ij}=\tau^j(\log z)^{i-j}/(i-j)!$ for $i\ge j\ge1$. Under the conjugate Hodge cocharacter the comparison matrix is

$$
 P_z\overline{P_z}^{-1}\operatorname{diag}(t^j)\overline{P_z},
 \qquad \tau\longmapsto t\tau.
$$

At $t=0$ the difference of the two entries at $(d,0)$ is

$$
 \Delta_d-(-1)^d\sum_{h=0}^{d-1}
 \frac{(-2\log r)^h}{h!}\overline{\Delta_{d-h}}.
$$

After division by $c$ every term contributes positively, since $-(-1)^d\bar c/c=1$. Thus the transform of $\Delta_d/\tau$ has a pole at zero. The effective-period degree bound and the ring description would give a polynomial on the same orbit if this quotient belonged to $\mathcal P$. This proves the obstruction. Applying (1) and the lower-dimensional period calculation gives the exact criterion

$$
 \pi^j m(P_{n,N})\in\mathcal P\quad\Longleftrightarrow\quad j\ge n
 \quad (j\in\mathbb N).
$$

In particular the explicit polynomial gives a witness in $L_{n+1}\setminus L_n$.

## A second proof and algebraic independence

The field statement goes further. Given a starting level $k$, take any family of pairs $(n,N)$ with $n\ge\max(1,k)$, $N\ge2^{n+1}$, such that the parameters $N$ at each fixed $n$ are multiplicatively independent. The family of numbers $m(P_{n,N})$ is jointly algebraically independent over $B_k$. There is no independence condition across levels. Taking just one parameter shows transcendence over $B_n$ for every permitted $N$. Taking all sufficiently large primes at every level gives a simultaneous explicit example.

Here is the derivation argument, with $L_j(z)=\operatorname{Li}_{j+1}(z)$ for $j\ge0$. The upstream velocity theorem supplies the projection $D\mapsto D_{[s]}$ of a complex field derivation to the shift $-s$ under the **first Hodge index**. For a period presentation in $j<s$ real variables the relevant Hodge filtration lies between $0$ and $j$. The indicated shift is zero on its comparison system. This is proved in [`Strict/Motion.lean`](Strict/Motion.lean) using the cell capture theorem. A positive-shift component also kills $\tau$. Hence $D_{[n+1]}$ annihilates $B_n$.

Fix $n$ and one parameter $N$. Choose logarithm derivations $D,E$ killing $\tau$, rational-valued on the space of algebraic logarithms. Prescribe $D(\log M)=1$ at $M=N$ and $0$ at every other parameter $M$ of this level. Prescribe $E(\log N)=0$ and

$$
 E\!\left(\log\frac{N+c}{N-c}\right)=1.
$$

For odd $n$ one can additionally kill every $\log M$ with $E$. Indeed the unit-circle ratio has trace $2(N^2-1)/(N^2+1)$ strictly between $1$ and $2$, excluding a root of unity. For even $n$ the ratio is $(N+1)/(N-1)$ or its inverse. It is distinct from $1$ and has valuation zero at any prime dividing $N$, so its logarithm is independent of $\log N$ modulo $\mathbb Q\tau$. The extension of these rational prescriptions to field derivations uses the upstream logarithm independence theorem.

Let $A=D_{[1]}$, $B=E_{[1]}$ in the following calculation. For $F_j=L_j(c/M)-L_j(-c/M)$ the adjacent matrix entries give

$$
 A F_{j+1}=u F_j,\qquad B F_{j+1}=v F_j,\qquad
 u=-D(\log M),\quad v=-E(\log M).
$$

Also $B F_0=E(\log((M+c)/(M-c)))$, with the corresponding identity for $A$. All branch ambiguities are killed by the choice of the derivations. Starting at $H_0=B$ and putting $H_{j+1}=[H_j,A]$ gives

$$
 H_nF_n=u^{n-1}(u B F_0-v A F_0).
$$

This is nonzero for $M=N$. When $M\ne N$ there is a spare factor $u$ if $n>1$. In the case $n=1$ both $u$ and $v$ are zero. The commutator kills both endpoint logarithms. Consequently the final projection to shift $-(n+1)$ preserves its value on $F_n$ by the extreme-row formula in [`Strict/Step.lean`](Strict/Step.lean).

This derivation kills $B_n$, distinguishes the selected witness at level $n$ by (1), and vanishes on every witness of smaller level. Triangularity proves joint algebraic independence. See [`Strict/Slices.lean`](Strict/Slices.lean). Countability of the sets of presentations and polynomials gives, for $1\le n<m$,

$$
\operatorname{trdeg}_{F_n}F_m
=\operatorname{trdeg}_{B_n}B_m
=\operatorname{trdeg}_{B_n} B_n(L_{n+1})=\aleph_0.
$$

The rate of growth in [`Witness/Growth.lean`](Witness/Growth.lean) also yields a strictly increasing unbounded independent sequence in every gap.

## Related work

The strict inclusion itself has a [separate public argument using Lalín's formula](https://github.com/mihai14feb/boyd-strict-hierarchy-atg/tree/74921648bf8af0bcd7e1470281873534d591c78f). The odd-exponent endpoint trace calculation and the use of iterated brackets have a close precedent in [Henriksson, §7](https://hexagonmath.org/pdf/2612.07714v1#page=11). The integer family, the projection against all bounded-dimensional integrals and the relative field statements are the focus here. No claim to priority is intended. The upstream inputs come from the [pinned Lean sources](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence).
