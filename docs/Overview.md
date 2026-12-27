# Normality of the type A isospectral commuting variety

[Abstract](../README.md#abstract) · [Read PDF](../Type_A_Isospectral_Commuting_Variety.pdf) · [TeX source](../source/Type_A_Isospectral_Commuting_Variety.tex)

A pair of commuting complex $`n\times n`$ matrices has a joint spectrum of $`n`$ points in $`ℂ^2`$, counted with multiplicity. The reduced isospectral commuting variety $`𝔛_n`$ parametrizes such pairs together with an ordering of these points.

[Theorem 1.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L109-L118) asserts normality for $`{𝔤𝔩}_n`$ and $`{𝔰𝔩}_n`$ for every $`n\geq 1`$. [Ginzburg](https://arxiv.org/abs/1108.5367v2) proved that the normalization is Gorenstein with trivial canonical sheaf. Normality identifies the variety with its normalization, proving Haiman's Gorenstein conjecture.

## Normality and the small quantum group

Two restrictions of $`𝔛_n`$ enter the calculation of the center. Over the zero pair, the ordered eigenvalues generate the [diagonal coinvariant ring](../source/Type_A_Isospectral_Commuting_Variety.tex#L593-L625). Over diagonal pairs, the scheme is the [reduced union of the permutation graphs](../source/Type_A_Isospectral_Commuting_Variety.tex#L631-L638). The first restriction gives the dimensions of the block centers. The second enters the trace calculation for the weight-graded principal block.

Let $`n\geq 2`$ and let $`\zeta`$ have odd order $`\ell>n`$ coprime to $`n`$. For a block $`u_\zeta^\omega`$ of the small quantum group of $`{𝔰𝔩}_n`$, the multiplicities of the residues of $`\omega+\rho`$ determine a [parabolic subgroup](../source/Type_A_Isospectral_Commuting_Variety.tex#L674-L699) $`P\subset\mathrm{PGL}_n`$ with Weyl group $`W_P`$. By the [duality of Hemelsoet, Lachowska and Qi](../source/Type_A_Isospectral_Commuting_Variety.tex#L701-L710), the center is dual as an $`\mathrm{SL}_n`$-module to the $`W_P`$-invariants in the coordinate ring of the zero fiber of the normalization. The action is therefore trivial.

## Outline of the argument

[Lemma 2.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L165-L181) reduces normality to the triviality of the $`\mathrm{GL}_n`$-action on this fiber ring. For tensor covariants with $`m>0`$ inputs and outputs, the last cohomology of a [complex of partial matchings](../source/Type_A_Isospectral_Commuting_Variety.tex#L182-L216) measures the obstruction to spanning the covariants by insertions of matrix polynomials.

[Proposition 5.4](../source/Type_A_Isospectral_Commuting_Variety.tex#L547-L563) identifies the complex with a derived direct image from the isospectral Hilbert scheme. The fibers have dimension at most $`m-1`$, so the obstruction in degree $`m`$ vanishes. On the zero fiber each insertion is a scalar multiple of the identity. [Induction on the number of inputs](../source/Type_A_Isospectral_Commuting_Variety.tex#L565-L590) proves triviality and hence normality.

### From the principal block to all blocks

Let $`\check T\subset\mathrm{SL}_n`$ be the diagonal torus and $`\check\Lambda=X^*(\check T)`$. Write $`\mathrm{Fl}_{ts}^P`$ for the [affine Spaltenstein fiber](../source/Type_A_Isospectral_Commuting_Variety.tex#L755-L779) of a regular diagonal element $`s`$ multiplied by the loop parameter $`t`$. [Theorem 8.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L780-L798) gives the specialization of the completed equivariant isomorphism of Bezrukavnikov, Boixeda Alvarez, Shan and Vasserot (BBASV) in every block,

```math
H^\bullet(\mathrm{Fl}_{ts}^{P},ℂ)
\xrightarrow{\sim} Z(u_\zeta^\omega\text{-}\mathrm{mod}^{\check\Lambda}).
```

The target is the center of the category of finite-dimensional weight-graded modules. [Proposition 9.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L984-L1091) treats the principal block. [Translation out of a wall](../source/Type_A_Isospectral_Commuting_Variety.tex#L1208-L1224) extends surjectivity to every block.

Translation by $`\lambda\in\check\Lambda`$ corresponds to shifting the grading by $`\ell\lambda`$. Taking translation invariants gives an isomorphism onto the **torus-invariant block center**. By [Corollary 7.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L712-L728) this is the whole center. A dimension comparison identifies the translation invariants with the extended affine Weyl group invariants, giving [equation (16)](../source/Type_A_Isospectral_Commuting_Variety.tex#L1229-L1256),

```math
H^\bullet(\mathrm{Fl}_{ts}^P,ℂ)^{W_{\mathrm{ex}}}
= H^\bullet(\mathrm{Fl}_{ts}^P,ℂ)^{\check\Lambda}
\xrightarrow{a_\omega}
Z(u_\zeta^\omega)^{\check T}
= Z(u_\zeta^\omega).
```

## Conjectures in type A

| Conjecture | Assertion in type A | Manuscript |
| --- | --- | --- |
| [Haiman 8.2](https://library.slmath.org/books/Book38/files/haiman.pdf#page=45) | $`𝔛_n`$ is Gorenstein. | [Theorem 1.1 and its consequence](../source/Type_A_Isospectral_Commuting_Variety.tex#L109-L118) |
| [Hemelsoet–Lachowska–Qi 1.4](https://arxiv.org/abs/2612.35117v1) | $`\mathrm{SL}_n`$ acts trivially on every block center. | [Corollary 7.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L712-L728) |
| [Lachowska–Qi II, 3.14](https://arxiv.org/pdf/1703.02457v3#page=23) | $`\dim Z(u_\zeta)=\frac{1}{(n+1)\ell}\binom{(n+1)\ell}{n}`$. | [Equation (9)](../source/Type_A_Isospectral_Commuting_Variety.tex#L719-L752) |
| [BBASV 4.2](https://doi.org/10.1017/S1474748026102011) | Specialization gives an algebra isomorphism for each weight-graded block. | [Theorem 8.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L787-L794) |
| [Lachowska–Qi I, 4.9](https://arxiv.org/pdf/1604.07380v3#page=37) | After regrading, the principal center is the sign twist of the diagonal coinvariants as a bigraded $`𝔖_n`$-module. | [Remark 11.3](../source/Type_A_Isospectral_Commuting_Variety.tex#L1329-L1342) |

### Related statements

[Corollary 11.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L1297-L1327) describes multiplication on $`W_P`$-invariant diagonal harmonics by composition of commuting differential operators. The unit is $`\Delta_P`$. For $`n=3`$ the three Levi types give centers of dimensions $`16,6,1`$. For type $`(2,1)`$ the [six-dimensional algebra](../source/Type_A_Isospectral_Commuting_Variety.tex#L1344-L1355) is isomorphic to $`ℂ[\partial_{a_3},E_1]/(\partial_{a_3},E_1)^3`$.
