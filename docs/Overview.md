# Outline of the proof

[Paper](../Type_A_Isospectral_Commuting_Variety.pdf) · [Statements and hypotheses](../README.md#main-results) · [Source](../source/Type_A_Isospectral_Commuting_Variety.tex)

## The zero fiber criterion and type A, Sections 1–5

For a connected complex reductive group $`G`$ with maximal torus $`T`$, Definition 1.1 realizes $`{𝔛}_G`$ as a Zariski closure. Write $`{𝔛}_G^\nu`$ for its normalization. An invariant function on the normalization restricts to a rational function on $`{𝔱}^2`$. Its monic equation restricts to a monic equation on the diagonal copy of $`{𝔱}^2`$. Hence the rational function is a polynomial.

If $`G`$ acts trivially on the coordinate ring of the scheme-theoretic zero fiber, exactness of invariants lifts every function on it to such a polynomial. Graded Nakayama gives normality. Conversely, when $`{𝔛}_G`$ is normal the Cartan coordinates generate the fiber ring, so the action is trivial. This proves Lemma 2.1.

Take $`G=\mathrm{GL}_n`$. The Cartan coordinates are the ordered joint eigenvalues $`z_i`$ of the commuting matrices $`x,y`$.

By Lemma 1.3 the matrix entries of tensor covariants span $`\mathbb C[{𝔛}_n^\nu]`$. It suffices to show that their restrictions to the fiber are fixed by $`\mathrm{GL}_n`$.

### The two input actions

Fix $`n`$ and let $`m>0`$. In the complex of Definition 2.2 the plane coordinates $`p_k`$ refer to the output factors. The input permutations and the operators $`h(q_j)`$ of Definition 2.4 fix the base. On the term of degree $`m`$, the latter substitute $`h(x,y)v_j`$ for the $`j`$th input. The calculation for $`m=2`$ in Example 2.5 shows that applying an input polynomial before averaging can give a nonzero invariant even when averaging alone gives zero.

### Extension in Proposition 5.1

Over the locus of distinct points, match the basis of tensors with the evaluation functionals on the orderings of the $`p_k`$. The two input actions agree. The proof first extends the maps in both directions over $`U_1`$.

Along a stratum of codimension $`2r`$ with $`r\ge 2`$, the bounds in (8) give uniqueness. The only obstruction is a map from degree $`r-1`$ cohomology of the source to degree $`r`$ local cohomology of the target. Its image has no input invariants by Lemma 4.7 and exactness of averaging. It is preserved by the input polynomials. The two directions use this fact as follows.

- **Maps to the complex of covariants.** Where the source can be nonzero the $`z_i`$ are distinct. Lemma 4.11 and (9) make the obstruction image a stable subquotient of the degree-$`r`$ term. The input polynomials project onto the summands indexed by ordered tuples of input values. The stabilizer of a tuple acts trivially on its summand. Summing translates of a nonzero element over the orbit gives a nonzero invariant, by projection back to the original summand. Lemma 4.10 therefore forces the image to vanish.
- **Maps to the McKay transform (5).** Evaluation at $`1`$ is invariant and kills the obstruction image. The identity $`\mathrm{ev}_h(\lambda)=\mathrm{ev}_1(h\lambda)`$ gives the same conclusion for every polynomial $`h`$. Choose polynomial generators of the Procesi bundle. Lemma 4.8 applied to the locally free cokernel of the dual inclusion shows that the corresponding evaluations are jointly injective on degree-$`r`$ local cohomology.

### Induction in Theorem 5.2

For $`m>0`$ the fibers of the projection to the ordered points have dimension less than $`m`$. Hence the transform has zero cohomology in degree $`m`$. The last differential is surjective. To see how the induction works, fix a summand of degree $`m-1`$. Suppose the factor of degree zero is in position $`k`$ and the basis element there is $`h\otimes e_j`$, where $`h`$ is a monomial in $`a,b`$. Its coefficient takes every input except $`v_j`$ and has every output except position $`k`$. The differential inserts

```math
(-1)^{k-1}h(x,y)v_j
```

in that position. A bijection from the remaining output positions to the remaining input indices extends to a permutation by sending $`k`$ to $`j`$. This proves the induction on $`m`$, starting with the invariant functions at $`m=0`$. It gives generators of the form

```math
v_1\otimes\cdots\otimes v_m\longmapsto
\bigotimes_{k=1}^m h_k(x,y)v_{\sigma(k)},\qquad
\sigma\in{𝔖}_m,\quad h_k\in\mathbb C[a,b].
```

On the fiber over $`x=y=0`$, the operators $`h_k(x,y)`$ become $`h_k(0,0)`$ times the identity. All entries restrict to polynomials in the $`z_i`$. Lemmas 1.3 and 2.1 give normality. Ginzburg’s theorem on the normalization gives the assertion on the canonical sheaf.

## The other simple types, Section 6

Let $`E`$ be a nontrivial simple $`G`$-module in which twice a root is never a weight. The Weyl group acts on the zero weight space $`E^T`$. For a root $`\alpha`$, let $`s_\alpha`$ be the reflection in $`H_\alpha=\ker\alpha`$. The root $`{𝔰𝔩}_2`$ identifies the kernel on $`E^T`$ of a nonzero root vector with the fixed space of $`s_\alpha`$.

Lemma 6.1 applies to polynomial maps $`F`$ with $`F(H_\alpha\times H_\alpha)\subset (E^T)^{s_\alpha}`$. This condition cancels the possible simple pole of the associated rational $`G`$-equivariant map along each boundary divisor. Normality would give a regular extension. Restricting an equivariant polynomial lift to the diagonal would then express $`F`$ as a sum of polynomial multiples of Weyl-equivariant maps.

| Type | Representation $`E`$ | Zero weight space |
| --- | --- | --- |
| $`B_2`$ | Standard representation of $`\mathrm{SO}_5`$ | A line |
| $`G_2`$ | Trace-zero complex octonions | A line |
| $`D_4`$ | Adjoint representation on $`{𝔰𝔬}_8`$ | $`{𝔱}`$ |

In the first two cases a long root reflection fixes the line and negates any alternating form on $`{𝔱}`$. This rules out the expression of Lemma 6.1 for a nonzero alternating bilinear map. In type $`D_4`$ the fixed space is $`H_\alpha`$. When both fourth coordinates vanish, the quartic map in Proposition 6.2 would have to take values in the span of its two arguments. The pair $`(1,0,1,0),(0,1,1,0)`$ gives $`(1,1,-1,0)`$ outside that span.

Lemma 6.3 pulls normality back along a smooth conjugation map. The product of $`G`$ and the variety for the Levi subgroup is closed in this pullback and has the same local dimension. Normality of the pullback identifies the two germs. Translation and dilation give normality of the entire Levi variety. The Dynkin diagrams now give Theorem 6.4.

## The zero fiber, block centers and affine Springer fibers, Sections 7–8

For the traceless variety Hemelsoet, Lachowska and Qi identify the invariant part of the zero fiber ring with diagonal coinvariants [HLQ2, Proposition 3.6]. Theorem 5.2 and Lemma 2.1 remove the invariants. In the general linear case the scalar coordinates vanish on the zero fiber. This proves Corollary 7.2.

Write $`P\subset\mathrm{PGL}_n`$ for the parabolic attached to the block. For $`p\in H^\bullet(\mathrm{PGL}_n/P,\mathbb C)`$ and a polynomial $`u(z)`$ of degree less than $`n`$ with $`u(0)=0`$, put

```math
\lambda_{p,u}(f)=\int_{\mathrm{PGL}_n/P}p\,f(a,u(a)).
```

By apolarity, $`\lambda_{1,0}`$ spans the line of the partial Vandermonde. The commuting operators of [HLQ2, Proposition 4.1] generate the dual from this line. Exponentiating the polarizations gives substitution of $`b+u(a)`$ for $`b`$. Thus the functionals span, and composition gives $`\lambda_{p,u}\lambda_{q,v}=\lambda_{pq,u+v}`$. Transposing gives the diagonal formula of Proposition 7.4. For the full flag variety it reads

```math
\Delta_B[f]=\delta_{\mathrm{PGL}_n/B}(a',a'')\,f(a',b'+b'').
```

Corollary 7.2 and [HLQ2, Theorem 1.3] show that $`\mathrm{SL}_n`$ acts trivially on each block center. The operator presentation of the invariant center in [HLQ2, Propositions 4.8 and 5.2] therefore identifies the full block center with the dual algebra of Lemma 7.3. This proves Corollary 8.3.

### Translation invariants

Let $`T\subset\mathrm{SL}_n`$ be the diagonal torus. The lattice $`\Lambda=X^*(T)`$ acts on $`\mathrm{Fl}_{ts}^P`$ through the diagonal torus of $`\mathrm{PGL}_n`$. Under $`t=z^\ell`$ the translation $`\lambda(t)`$ becomes $`\lambda(z)^\ell`$. The block decomposition and the embedding of [BBASV, Lemma 2.6, Theorem 4.1(b) and Remark 4.3] give

```math
H^\bullet(\mathrm{Fl}_{ts}^P,\mathbb C)^{W_{\mathrm{ex}}}
\subseteq H^\bullet(\mathrm{Fl}_{ts}^P,\mathbb C)^\Lambda
\hookrightarrow Z(u_\zeta^\omega)^T,
\qquad W_{\mathrm{ex}}=\Lambda\rtimes{𝔖}_n.
```

By [HLQ2, Corollary 1.2 and Section 3.6] the first term has the dimension of the $`\mathrm{SL}_n`$-invariant center. By Corollary 8.3 this is the whole block center, hence also the $`T`$-invariant center. Both arrows are therefore isomorphisms of algebras. This proves Corollary 8.6.

The diagonal commutes with translations, so the diagonal coproduct descends to $`H_\bullet(\mathrm{Fl}_{ts}^P,\mathbb C)_\Lambda`$. Its full dual is the algebra of translation invariants in ordinary cohomology. It is finite-dimensional by Corollary 8.6. Duality gives Corollary 8.7, with the coproduct of Proposition 7.4 on the zero fiber.
