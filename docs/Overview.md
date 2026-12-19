# Normality of the type A isospectral commuting variety

[Abstract](../README.md#abstract) · [Read PDF](../Type_A_Isospectral_Commuting_Variety.pdf) · [TeX source](../source/Type_A_Isospectral_Commuting_Variety.tex)

A pair of commuting complex $`n \times n`$ matrices has a joint spectrum of $`n`$ points in $`ℂ^2`$, counted with multiplicity. Ginzburg's reduced isospectral commuting variety $`𝔛_n`$ parametrizes such pairs together with an ordering of these points.

[Theorem 1.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L138-L168) asserts that $`𝔛_n`$ is **normal** for every $`n \geq 1`$. Subtracting the scalar parts of the two matrices gives the corresponding result for $`{𝔰𝔩}_n`$. The reduction matters even for $`{𝔰𝔩}_2`$, where the [unreduced fiber product has nilpotents](../source/Type_A_Isospectral_Commuting_Variety.tex#L185-L202).

## Normality and the small quantum group

[Ginzburg](https://arxiv.org/abs/1108.5367v2) proved that $`𝔛_n`$ is smooth in codimension one and that its normalization is Gorenstein. Thus normality implies Haiman's Gorenstein conjecture. Conversely, the Gorenstein property implies Serre's condition $`S_2`$, so Serre's criterion gives normality.

The same question arises in the representation theory of the small quantum group. Fix $`n \geq 2`$ and a root of unity $`\zeta`$ of odd order $`\ell > n`$ with $`\gcd(\ell,n)=1`$. Write $`u_\zeta \subset U_\zeta`$ for the small and Lusztig quantum groups of $`{𝔰𝔩}_n`$. Let $`u_\zeta^0`$ be the principal block.

In [Corollary 5.2](https://arxiv.org/pdf/2612.22500v1#page=16), Hemelsoet, Lachowska and Qi establish the equivalences

```math
𝔛_n \text{ is normal}
\quad\Longleftrightarrow\quad
Z(u_\zeta^0) = Z(u_\zeta^0)^{\mathrm{SL}_n}
\quad\Longleftrightarrow\quad
\dim Z(u_\zeta^0) = (n+1)^{n-1}.
```

They determined the invariant part for every $`n`$ and verified normality for $`2 \leq n \leq 8`$.

## Outline of the argument

Let $`V=ℂ^n`$. Write $`A_n=ℂ[𝔛_n]`$ and let $`B_n`$ be its integral closure. If $`B_n/A_n\ne 0`$, [Schur–Weyl duality](../source/Type_A_Isospectral_Commuting_Variety.tex#L143-L156) gives a nonzero $`\mathrm{GL}(V)`$-equivariant map

```math
\det V \otimes V^{\otimes m}
\longrightarrow (B_n/A_n) \otimes V^{\otimes(n+m)}.
```

Choose the least $`m \geq 0`$ admitting such a map. Reductivity gives a lift with coefficients in $`B_n`$.

For $`m=0`$, restriction to diagonal matrices gives a polynomial on each permutation graph. The polynomials agree along pairwise diagonals. By [Appendix A](../source/Type_A_Isospectral_Commuting_Variety.tex#L2497-L2517), they are restrictions of a single polynomial. [Lemma 2.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L267-L305) deduces that all coefficients of the lift lie in $`A_n`$, ruling out $`m=0`$.

For $`m>0`$, [Proposition 4.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L677-L715) compares a complex of partial matchings with a derived Hom between two permutation graph rings. Bounds on local cohomology extend the comparison across the strata where spectral points collide. By [Corollary 4.3](../source/Type_A_Isospectral_Commuting_Variety.tex#L718-L732), the lift is a sum of insertions of matrix polynomials into covariants with $`m-1`$ inputs. By minimality their coefficients lie in $`A_n`$, so the original map is zero, a contradiction.

### From the principal block to all blocks

Let $`\Lambda`$ be the weight lattice, $`t=z^\ell`$ and $`s\in {𝔭𝔤𝔩}_n`$ a regular diagonal element. On the affine Spaltenstein fiber of $`z^\ell s`$, the fixed locus of loop rotation by $`\zeta`$ is a [disjoint union](../source/Type_A_Isospectral_Commuting_Variety.tex#L1429-L1467) of fibers $`\mathrm{Fl}_{ts}^{P}`$, one for each block $`u_\zeta^\omega`$. The parabolic $`P`$ records the multiplicities of the residues of the shifted weight $`\omega+\rho`$ modulo $`\ell`$. The [principal block](../source/Type_A_Isospectral_Commuting_Variety.tex#L2182-L2201) gives the affine Springer fiber $`\mathrm{Fl}_{ts}`$.

[Section 7](../source/Type_A_Isospectral_Commuting_Variety.tex#L1469-L1488) uses traces on projective modules to show that the completed equivariant isomorphism of Bezrukavnikov, Boixeda Alvarez, Shan and Vasserot (BBASV) specializes in each block to

```math
H^\bullet(\mathrm{Fl}_{ts}^{P},ℂ)
\xrightarrow{\sim} Z(u_\zeta^\omega\text{-}\mathrm{mod}^{\Lambda}).
```

The target is the center of the category of finite-dimensional weight-graded modules in the block. Taking invariants under translations by $`\Lambda`$ gives an isomorphism $`a_\omega`$ onto the torus-invariant part of the block center.

[Theorem 8.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L2222-L2258) describes multiplication in the block center by differential operators on diagonal harmonics. The comparison with the cup product in [§8.4](../source/Type_A_Isospectral_Commuting_Variety.tex#L2488-L2493) gives an abstract isomorphism of bigraded algebras. The draft leaves open whether it agrees with the geometric identification of the quantum center.

## Conjectures in type A

The draft addresses seven numbered conjectures, one due to Haiman, five to Lachowska and Qi (LQ1–3), and one to BBASV. The table gives the precise assertions in type A under the hypotheses above. Write $`ℬ`$ for the full flag variety and $`\mathrm{DC}_n`$ for the diagonal coinvariant ring.

| Conjecture | Assertion in type A | Manuscript |
| --- | --- | --- |
| [Haiman 8.2](https://library.slmath.org/books/Book38/files/haiman.pdf#page=45) | $`𝔛_n`$ is Gorenstein. | [§1](../source/Type_A_Isospectral_Commuting_Variety.tex#L170-L177), [Proposition 5.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L791-L827) |
| [LQ1 4.7](https://arxiv.org/pdf/1604.07380v3#page=36) | $`\mathrm{SL}_n`$ acts trivially on $`H^i(T^\ast ℬ,\bigwedge^j T_{T^\ast ℬ})_{-i-j}`$. | [§8.4](../source/Type_A_Isospectral_Commuting_Variety.tex#L2389-L2401) |
| [LQ1 4.9](https://arxiv.org/pdf/1604.07380v3#page=37) | After regrading, $`Z(u_\zeta^0) \cong \mathrm{DC}_n \otimes \mathrm{sgn}`$ as bigraded $`𝔖_n`$-modules. | [§8.3](../source/Type_A_Isospectral_Commuting_Variety.tex#L2376-L2387) |
| [LQ2 3.13](https://arxiv.org/pdf/1703.02457v3#page=22) | $`\mathrm{SL}_n`$ acts trivially on the full center $`Z(u_\zeta)`$. | [Corollary 8.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L2081-L2099) |
| [LQ2 3.14](https://arxiv.org/pdf/1703.02457v3#page=23) | $`\displaystyle \dim Z(u_\zeta)=\frac{1}{(n+1)\ell}\binom{(n+1)\ell}{n}`$. | [Corollary 8.1, (25)](../source/Type_A_Isospectral_Commuting_Variety.tex#L2091-L2099) |
| [LQ3 3.13](https://arxiv.org/pdf/1912.08783v2#page=20) | $`Z(u_\zeta)=Z(U_\zeta)\cap u_\zeta`$. | [Corollary 8.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L2081-L2099) |
| [BBASV 4.2](https://doi.org/10.1017/S1474748026102011) | Specialization gives an algebra isomorphism in each weight-graded block. | [Theorem 7.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L1473-L1486) |

The triviality assertion of LQ2 3.13 is equivalent to LQ3 3.13 in their common range since $`Z(u_\zeta)^{\mathrm{SL}_n}=Z(U_\zeta)\cap u_\zeta`$. Lachowska and Qi [conjectured the dimension formula](../source/Type_A_Isospectral_Commuting_Variety.tex#L2176-L2180) for primes $`\ell>n+1`$.

### Related statements

[BBASV (p. 74)](https://doi.org/10.1017/S1474748026102011) announced a proof of Conjecture 4.16 in type A, so this conjecture is counted separately. For the extended affine Weyl group $`W_{\mathrm{ex}}=\Lambda\rtimes 𝔖_n`$, [Corollary 8.1](../source/Type_A_Isospectral_Commuting_Variety.tex#L2081-L2099) states that $`a_\omega`$ induces an isomorphism

```math
H^\bullet(\mathrm{Fl}_{ts}^{P},ℂ)^{W_{\mathrm{ex}}}
\xrightarrow{\sim} Z(u_\zeta^\omega).
```

[Haiman's prediction of normality](https://doi.org/10.4310/CDM.2002.v2002.n1.a2) and [Ginzburg's question in §2.5](https://arxiv.org/pdf/1108.5367v2#page=16) are unnumbered. By [Section 5.2](../source/Type_A_Isospectral_Commuting_Variety.tex#L842-L892), normality is equivalent to the equality of the Hodge and order filtrations on the Harish-Chandra module, with Ginzburg's shift.

[Carlsson and Mellit](https://doi.org/10.1112/S0010437X24007760) credit Boixeda Alvarez and Losev with the proof of Conjecture 5.8, which implies Conjecture 5.10. [Appendix A.6](../source/Type_A_Isospectral_Commuting_Variety.tex#L2912-L3024) treats both. Neither enters the count.
