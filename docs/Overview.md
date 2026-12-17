# Normality of the type A isospectral commuting variety

[Abstract](../README.md#abstract) · [Read PDF](../Type_A_Isospectral_Commuting_Variety.pdf) · [TeX source](../source/Type_A_Isospectral_Commuting_Variety.tex)

A pair of commuting complex $`n \times n`$ matrices has a joint spectrum of $`n`$ points in $`ℂ^2`$, counted with multiplicity. Ginzburg's reduced isospectral commuting variety $`𝔛_n`$ parametrizes such pairs together with an ordering of these points.

[Theorem 1.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L135-L138) asserts that $`𝔛_n`$ is **normal** for every $`n \geq 1`$. Subtracting the scalar parts of the two matrices gives the corresponding result for $`{𝔰𝔩}_n`$.

## Normality and the small quantum group

[Ginzburg](https://arxiv.org/abs/1108.5367v2) proved that $`𝔛_n`$ is smooth in codimension one and that its normalization is Gorenstein. Thus normality implies Haiman's Gorenstein conjecture. Conversely, the Gorenstein property implies Serre's condition $`S_2`$, so Serre's criterion gives normality.

The same question arises in the representation theory of the small quantum group. Fix $`n \geq 2`$ and a root of unity $`\zeta`$ of odd order $`\ell > n`$ with $`\gcd(\ell,n)=1`$. Write $`u_\zeta \subset U_\zeta`$ for the small and Lusztig quantum groups of $`{𝔰𝔩}_n`$. Let $`𝔷_0`$ be the center of the principal block of $`u_\zeta`$.

In [Corollary 5.2](https://arxiv.org/pdf/2612.22500v1#page=16), Hemelsoet, Lachowska and Qi establish the equivalences

```math
𝔛_n \text{ is normal}
\quad\Longleftrightarrow\quad
𝔷_0 = 𝔷_0^{\mathrm{SL}_n}
\quad\Longleftrightarrow\quad
\dim 𝔷_0 = (n+1)^{n-1}.
```

They determined the invariant part for every $`n`$ and verified normality for $`2 \leq n \leq 8`$.

## Outline of the argument

Let $`V=ℂ^n`$. Write $`A_n=ℂ[𝔛_n]`$ and let $`B_n`$ be its integral closure. For $`m \geq 0`$, consider the $`\mathrm{GL}(V)`$-equivariant maps

```math
\det V \otimes V^{\otimes m}
\longrightarrow B_n \otimes V^{\otimes(n+m)}.
```

As $`m`$ varies, these covariants [detect every simple constituent](../source/Type_A_Isospectral_Commuting_Variety.tex#L720-L748) of $`B_n/A_n`$. Thus to prove $`A_n=B_n`$ it suffices to show that all their coefficients belong to $`A_n`$.

For $`m=0`$, restriction to diagonal matrices gives a polynomial on each permutation graph. The polynomials agree along pairwise diagonals. By [Appendix A](../source/Type_A_Isospectral_Commuting_Variety.tex#L2336-L2356), they are restrictions of a single polynomial, so the coefficients descend to $`𝔛_n`$.

For $`m>0`$, [Proposition 4.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L676-L718) compares a complex of partial matchings with a derived Hom between two permutation graph rings. Bounds on local cohomology extend the comparison across the strata where spectral points collide. The last differential is then surjective, which reduces the assertion to $`m-1`$.

### From the principal block to all blocks

Let $`\Lambda`$ be the weight lattice. For a regular semisimple element $`s`$, let $`𝒳`$ be the fixed locus of loop rotation by $`\zeta`$ on the affine Spaltenstein fiber associated with $`sz^\ell`$. Consider the specialization map of Bezrukavnikov, Boixeda Alvarez, Shan and Vasserot (BBASV)

```math
a\colon H^\bullet(𝒳,ℂ)
\xrightarrow{\sim} Z(u_\zeta\text{-}\mathrm{mod}^{\Lambda}).
```

The target is the center of the category of finite-dimensional weight-graded modules. [Section 7](../source/Type_A_Isospectral_Commuting_Variety.tex#L1400-L1443) uses the trace pairing on projective modules to show that $`a`$ is an isomorphism on each block.

## Conjectures in type A

One conjecture is due to Haiman, five to Lachowska and Qi (LQ1–3), and one to BBASV. For each of the seven, the literature surveyed yielded no proof covering every rank. Write $`ℬ`$ for the full flag variety and $`\mathrm{DC}_n`$ for the diagonal coinvariant ring.

| Conjecture | Assertion in type A | Manuscript |
| --- | --- | --- |
| [Haiman 8.2](https://library.slmath.org/books/Book38/files/haiman.pdf#page=45) | $`𝔛_n`$ is Gorenstein. | [Proposition 5.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L799-L847) |
| [LQ1 4.7](https://arxiv.org/pdf/1604.07380v3#page=36) | $`\mathrm{SL}_n`$ acts trivially on $`H^i(T^\ast ℬ,\bigwedge^j T_{T^\ast ℬ})_{-i-j}`$. | [§8.4](../source/Type_A_Isospectral_Commuting_Variety.tex#L2242-L2254) |
| [LQ1 4.9](https://arxiv.org/pdf/1604.07380v3#page=37) | After regrading, $`𝔷_0 \cong \mathrm{DC}_n \otimes \mathrm{sgn}`$ as bigraded $`𝔖_n`$-modules. | [§8.3](../source/Type_A_Isospectral_Commuting_Variety.tex#L2229-L2240) |
| [LQ2 3.13](https://arxiv.org/pdf/1703.02457v3#page=22) | $`\mathrm{SL}_n`$ acts trivially on the full center $`Z(u_\zeta)`$. | [Corollary 8.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L1958-L1973) |
| [LQ2 3.14](https://arxiv.org/pdf/1703.02457v3#page=23) | $`\displaystyle \dim Z(u_\zeta)=\frac{1}{(n+1)\ell}\binom{(n+1)\ell}{n}`$. | [Corollary 8.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L1958-L1973) |
| [LQ3 3.13](https://arxiv.org/pdf/1912.08783v2#page=20) | $`Z(u_\zeta)=Z(U_\zeta)\cap u_\zeta`$. | [Corollary 8.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L1958-L1973) |
| [BBASV 4.2](https://doi.org/10.1017/S1474748026102011) | The specialization map $`a`$ is an isomorphism of algebras. | [Theorem 7.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L1434-L1443) |

The two conjectures numbered 3.13 are equivalent in their common range since $`Z(u_\zeta)^{\mathrm{SL}_n}=Z(U_\zeta)\cap u_\zeta`$.

### Related statements

[BBASV (p. 74)](https://doi.org/10.1017/S1474748026102011) announced a proof of Conjecture 4.16 in type A, so this conjecture is counted separately. For the extended affine Weyl group $`W_{\ell,\mathrm{ex}}`$, [Corollary 8.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L1958-L1973) gives

```math
a\colon H^\bullet(𝒳,ℂ)^{W_{\ell,\mathrm{ex}}}
\xrightarrow{\sim} Z(u_\zeta)^{\mathrm{SL}_n}.
```

[Haiman's prediction of normality](https://doi.org/10.4310/CDM.2002.v2002.n1.a2) and [Ginzburg's question in §2.5](https://arxiv.org/pdf/1108.5367v2#page=16) are unnumbered. By [Section 5.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L849-L895), normality is equivalent to the equality of the Hodge and order filtrations on the Harish-Chandra module, with Ginzburg's shift.

[Carlsson and Mellit](https://doi.org/10.1112/S0010437X24007760) credit Boixeda Alvarez and Losev with the proof of Conjecture 5.8, which implies Conjecture 5.10. [Appendix A](../source/Type_A_Isospectral_Commuting_Variety.tex#L2711-L2813) treats both. Neither enters the count.
