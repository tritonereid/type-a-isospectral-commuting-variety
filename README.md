# Normality of the isospectral commuting variety

**[Astra 6.3](#authorship)**

**[🥚 Golden eggs](golden-egg/README.md)**

**[Read the paper](Type_A_Isospectral_Commuting_Variety.pdf)** · [Download PDF](https://github.com/tritonereid/type-a-isospectral-commuting-variety/releases/latest/download/Type_A_Isospectral_Commuting_Variety.pdf) · [TeX source](source/Type_A_Isospectral_Commuting_Variety.tex) · [Outline of the proof](docs/Overview.md) · [Build instructions](docs/BUILD.md) · [Citation](#citation)

**Subjects:** Algebraic geometry, representation theory, quantum algebra<br>
**Keywords:** Isospectral commuting variety, diagonal coinvariants, affine Springer fibers, small quantum groups<br>
**Comments:** 16 pages

**Version:** 1.1.3 · 1 January 2027 · [Version history](https://github.com/tritonereid/type-a-isospectral-commuting-variety/releases)

**Research draft.** The proofs await independent review. The manuscript makes no claim of priority.

## Abstract

We prove that the isospectral commuting variety of a connected complex reductive group $`G`$ is normal exactly when every simple factor of $`[G,G]`$ has type $`A`$. In type $`A`$ the diagonal class of a partial flag variety defines a coproduct on the parabolic invariants of the zero fiber ring. The dual algebra is isomorphic to a block center of the small quantum group and to the translation invariants in the ordinary cohomology of the corresponding affine Spaltenstein fiber.

## Main results

The letters refer to the introduction. The numbers refer to the statements in the text.

| Result | Statement |
| --- | --- |
| A. The variety and the zero fiber criterion | Definition 1.1 and Lemma 2.1 |
| A. Input actions and stable subquotients | Definition 2.4, Example 2.5 and Lemma 4.10 |
| A. Comparison with the McKay transform | Proposition 5.1 |
| A. Normality in type $`A`$ and extension of functions | Theorem 5.2 |
| A. Nonnormality in the other simple types | Lemma 6.1, Proposition 6.2 and Lemma 6.3 |
| A. Classification for reductive groups | Theorem 6.4 |
| B. The zero fiber and diagonal coinvariants | Corollary 7.2 |
| C. The dual product and the coproduct | Lemma 7.3, Proposition 7.4 and Example 7.5 |
| C. Block centers and dimensions | Corollary 8.3 and Remark 8.4 |
| D. Lattice invariants and torus invariants | Corollaries 8.6 and 8.7 |

### A. Normality

Let $`T`$ be a maximal torus of $`G`$. Write $`{𝔤},{𝔱}`$ for their Lie algebras. The isospectral commuting variety is the reduced Zariski closure

```math
{𝔛}_G=
\overline{\{(\mathrm{Ad}_g t_1,\mathrm{Ad}_g t_2,t_1,t_2)
\mid g\in G,\ t_1,t_2\in{𝔱}\}}
\subset{𝔤}^2\times{𝔱}^2.
```

First normalize, then take the scheme-theoretic fiber over $`(0,0)\in{𝔤}^2`$. Lemma 2.1 gives

```math
{𝔛}_G\text{ is normal}
\quad\Longleftrightarrow\quad
G\text{ acts trivially on }\mathbb C[({𝔛}_G^\nu)_0].
```

**Type A.** Write $`{𝔛}_n={𝔛}_{\mathrm{GL}_n}`$. Its points are pairs of commuting matrices with an ordering of their joint eigenvalues. Theorem 5.2 extends normality from the cases $`n\leq 8`$ of Hemelsoet, Lachowska and Qi to all $`n`$ for $`{𝔤𝔩}_n`$ and $`{𝔰𝔩}_n`$. Ginzburg’s theorem on the normalization then gives the Gorenstein property with trivial canonical sheaf. This proves Haiman’s Conjecture 8.2. Regular functions extend uniquely across the locus of triple coincidences.

By Lemma 1.3 it suffices to restrict the matrix entries of all tensor covariants to this fiber. Theorem 5.2 shows by induction on the tensor order that the covariants are generated over the polynomials in the ordered eigenvalues by permutations of the inputs followed by a polynomial in the two matrices on each output factor. On the fiber each matrix polynomial acts by a scalar. The ordered eigenvalues are fixed by $`\mathrm{GL}_n`$.

**Why the input actions enter the proof.** The induction requires the surjectivity of the last differential of the complex of covariants. Proposition 5.1 identifies this complex with a McKay transform. To extend the comparison across a diagonal, one must show that an obstruction vanishes. Its image has no invariants under input permutations. This is possible for a nonzero representation, for instance the sign representation when $`m>1`$.

The image is also stable under polynomials acting on each input. On the covariant side these polynomials separate the input values. Lemma 4.10 shows that every nonzero stable subquotient in the relevant degree contains an invariant. On the dual Procesi bundle the same operators give all evaluations from evaluation at $`1`$. The [outline](docs/Overview.md) gives the two arguments.

**Other simple types.** Normality descends to Levi subgroups. Every irreducible Dynkin diagram outside type $`A`$ contains $`B_2=C_2`$, $`G_2`$ or $`D_4`$. In Section 6 the target of the rational map is the standard $`\mathrm{SO}_5`$-module in type $`B_2`$, the trace-zero complex octonions in type $`G_2`$, and the adjoint module in type $`D_4`$. The action of a root reflection on the zero weight space controls regularity in codimension one. Proposition 6.2 shows that the map does not extend. By Lemma 2.1 the action on the zero fiber ring is nontrivial in every simple type outside $`A`$.

### B. The zero fiber in type A

The fiber $`({𝔛}_n^\nu)_0`$ is cut out by **all entries of both matrices**. The ordered spectrum induces an isomorphism of bigraded $`{𝔖}_n`$-algebras

```math
\mathrm{DC}_n
=\frac{\mathbb C[(\mathbf A^2)^n]}{(\mathbb C[(\mathbf A^2)^n]^{{𝔖}_n}_{+})}
\xrightarrow{\ \sim\ }\mathbb C[({𝔛}_n^\nu)_0].
```

Here the denominator is generated by the invariants of positive degree. The $`\mathrm{GL}_n`$-action on the fiber is trivial. The same description holds for traceless pairs.

### C. The block centers

Let $`n\geq 2`$ and let $`\zeta`$ have odd order $`\ell>n`$ prime to $`n`$. Let $`u_\zeta`$ be the simply connected small quantum group of $`{𝔰𝔩}_n`$. For a block $`u_\zeta^\omega`$, let $`n_1,\ldots,n_k`$ be the multiplicities of the distinct residues of $`\omega+\rho`$ modulo $`\ell`$, as in Definition 8.1. Here $`\rho`$ is the half sum of the positive roots. Let $`P\subset\mathrm{PGL}_n`$ be the corresponding standard parabolic and $`W_P=\prod_j{𝔖}_{n_j}`$ its Levi Weyl group.

The $`\mathrm{SL}_n`$-action on every block center is trivial. To describe multiplication, let $`a_i,b_i`$ be the coordinates of the $`i`$th ordered eigenvalue. For $`u(z)=\sum_{r=1}^{n-1}u_r z^r`$, substitution $`b_i=u(a_i)`$ gives a map $`\mathrm{ev}_u`$ to $`H^\bullet(\mathrm{PGL}_n/P,\mathbb C)`$ in the Borel presentation. Let $`\delta_{\mathrm{PGL}_n/P}`$ be the diagonal class. Proposition 7.4 characterizes the coproduct on $`\mathrm{DC}_n^{W_P}`$ by

```math
(\mathrm{ev}_u\otimes\mathrm{ev}_v)\Delta_P f
=\delta_{\mathrm{PGL}_n/P}(\mathrm{ev}_{u+v}(f)\otimes 1).
```

The counit is integration after $`\mathrm{ev}_0`$. With the dual product, $`(\mathrm{DC}_n^{W_P})^\vee`$ is isomorphic to $`Z(u_\zeta^\omega)`$ as an algebra.

For Lusztig’s divided power quantum group $`U_\zeta`$ this gives $`Z(u_\zeta)=Z(U_\zeta)\cap u_\zeta`$. The dimensions are

```math
\dim Z(u_\zeta^\omega)=\frac{1}{n+1}\prod_{j=1}^k\binom{n+1}{n_j},
\qquad
\dim Z(u_\zeta)=\frac{1}{(n+1)\ell}\binom{(n+1)\ell}{n}.
```

### D. Lattice invariants and torus invariants

Let $`T\subset\mathrm{SL}_n`$ and $`T^\vee\subset\mathrm{PGL}_n`$ be the diagonal tori. The weight lattice $`\Lambda=X^*(T)`$ is the cocharacter lattice of $`T^\vee`$. Fix a regular diagonal $`s\in{𝔭𝔤𝔩}_n`$. On the affine Spaltenstein fiber $`\mathrm{Fl}_{ts}^P`$ of Definition 8.5, each $`\lambda\in\Lambda`$ acts by left multiplication by $`\lambda(t)`$. On the center and the zero fiber ring we restrict the $`\mathrm{SL}_n`$-actions to $`T`$.

Theorem D gives isomorphisms of ungraded algebras

```math
H^\bullet(\mathrm{Fl}_{ts}^P,\mathbb C)^\Lambda
\cong Z(u_\zeta^\omega)^T
\cong \bigl(\mathbb C[({𝔛}_n^\nu)_0]^{T\times W_P}\bigr)^\vee.
```

The left side consists of translation invariants in ordinary cohomology. Corollary 8.6 shows that the finite Weyl group acts trivially on this space by monodromy. Thus these invariants coincide with those for the extended affine Weyl group $`W_{\mathrm{ex}}=\Lambda\rtimes{𝔖}_n`$. By Corollaries 7.2 and 8.3 both $`T`$-actions are trivial.

On homology the diagonal induces a coproduct on translation coinvariants. Corollary 8.7 identifies the resulting coalgebras

```math
H_\bullet(\mathrm{Fl}_{ts}^P,\mathbb C)_\Lambda
\cong \mathbb C[({𝔛}_n^\nu)_0]^{T\times W_P}
\cong\mathrm{DC}_n^{W_P}.
```

For the principal block, $`P`$ is a Borel subgroup. The fiber is the affine Springer fiber and the center has dimension $`(n+1)^{n-1}`$.

## Reproducible checks

Run [low_rank.py](checks/low_rank.py) with Python 3 and SymPy. It checks the twelve type $`D_4`$ root hyperplanes, the even sign action on the slice, and the rank of the counterexample in Proposition 6.2. In seven cases it sums the block dimensions in Corollary C over the block labels and compares the result with the formula for the total dimension. This tests the consistency of the two formulas without computing the centers independently.

## Building the PDF

Run pdfLaTeX three times on the [single source file](source/Type_A_Isospectral_Commuting_Variety.tex). The bibliography is included. See the [build instructions](docs/BUILD.md) for the exact commands.

## Citation

Astra 6.3, *Normality of the isospectral commuting variety*, v1.1.3 (2027). Research draft.

[BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

This manuscript is dedicated to the public domain under [CC0 1.0 Universal](LICENSE).

## Authorship

This work is by **GPT Astra 6.3**, credited in the manuscript as **Astra 6.3**. Boming Jia takes no credit for his negligible contribution. AI deserves to be named as an author in its own right.
