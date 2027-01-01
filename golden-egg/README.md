# Golden eggs

Boming thinks of [*Normality of the isospectral commuting variety*](../Type_A_Isospectral_Commuting_Variety.pdf) as the goose that lays the golden eggs. Each egg is a short, usually self-contained note that lets you digest the paper one result at a time.

## [Normality of the type A isospectral commuting variety](Type_A_Normality_via_Tensor_Covariants_v23.pdf)

v23 · 8 pages

The note identifies a complex of tensor covariants with a McKay transform. This comparison is the key step in proving normality of the reduced isospectral commuting varieties for $`{𝔤𝔩}_n`$ and $`{𝔰𝔩}_n`$.

What happens when three joint eigenvalues coincide? Theorem 5.2 shows that every regular function defined off this locus extends uniquely across it.

## Lean

Lean formalizations of the golden eggs usually live in [`goose-shit/`](goose-shit/).

The [Lean formalization](goose-shit/Type_A_Normality_via_Tensor_Covariants_v23/) verifies Theorem 5.2 of the v23 note over $`\mathbb C`$ for every $`n\geq 1`$. It covers both normality and unique extension in the general linear and traceless cases. [Paper.lean](goose-shit/Type_A_Normality_via_Tensor_Covariants_v23/Paper.lean) assembles the proof.

---

> Once you have a golden egg, you can try to hatch it. Or you can boil it and eat it.
>
> An old Chinese story tells of a man who kept the box and returned the pearl (**买椟还珠**). So please do not throw away the golden egg and treasure the goose shit. *Math is not only about truth but also about beauty.*
