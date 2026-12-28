# Normality of the type A isospectral commuting varieties

This project verifies Theorem 5.2 of paper v23 over the complex numbers. Start with [Paper.lean](Paper.lean), a 73-line Lean proof assembled from the intermediate lemmas. It assembles the argument without importing `Proof.Normality` or `Proof.V24DirectNormal`. The library entry [Proof/Normality.lean](Proof/Normality.lean) contains three declarations.

| Lean declaration | Statement for every positive rank n |
| --- | --- |
| `IsoComm.V23.Main.normality` | Every stalk on each of the two reduced image closures is an integrally closed domain. |
| `IsoComm.V23.Main.rings` | Both affine coordinate rings are integrally closed domains. |
| `IsoComm.V23.Main.theorem52` | Both normality assertions hold and restriction of regular functions to the open with no triple joint eigenvalue is bijective in each case. |

The only parameters are `n : ℕ` and `hn : 0 < n`. No comparison isomorphism, geometric vanishing theorem or normality assumption appears as a premise.

## What the schemes are

[Definition 1.1](Proof/V23Closure.lean) uses the map sending an invertible frame and two diagonal matrices to the two simultaneous conjugates together with the ordered diagonal entries. The second image imposes zero trace on both diagonal matrices. The ideal is the vanishing ideal of the Zariski closure in the ambient polynomial spectrum. The lemmas `closure_support` and `closure_reduced` check the underlying closed set and radicality. See [Geometry.lean](Proof/Geometry.lean) for the definition of `NormalStalks` and [Statement.lean](Proof/Statement.lean) for `Extension`.

## How the proof follows v23

Write A for the reduced image ring and N for its normalization. The objective is to prove that the injective map A → N is surjective. The bridge between the geometry and this algebraic conclusion is the last differential of the covariant complex.

1. **Comparison on the first open, Proposition 5.1.** [BaseOpen.direct_extension](Proof/V24BaseOpenMain.lean) starts with the ordering map on U₁. [Induction.layer](Proof/V24InductionStep.lean) extends through each successive diagonal layer. [TestPush.obstruction_zero](Proof/V24TestPushExtension.lean) handles the map from covariants to (5), and [Forward.obstruction_zero](Proof/V24ForwardExtension.lean) handles its inverse. Both use the permutation and polynomial input actions. [Uniqueness](Proof/V24LayerUnique.lean) forces each composite to be the identity. [Induction.iso](Proof/V24InductionGlobal.lean) assembles the global isomorphism. The normality proof takes its underlying derived comparison in [DirectProof.geometric](Proof/V24DirectNormal.lean).
2. **The top degree in (5).** For any positive tensor order m, the number of distinct marked points is at least one. [Equation (4)](Proof/V19CovGeoFiber.lean) gives fiber dimension m minus the number of distinct marked points. This gives the strict bound below m in [FiberBound.strict_bound](Proof/V24FiberBoundGlobal.lean). The fiber estimate gives `FiberBound.push5_top`. [FiberBound.affine_top_of_iso](Proof/V24FiberBoundLast.lean) transfers the vanishing across the comparison. Thus `DirectProof.surjective` proves surjectivity of the last differential.
3. **Induction on tensor order.** [Last.top_of_surj](Proof/V23Descent.lean) converts surjectivity into the insertion relation at the last step of the signed complex. [Cov.coefficients_descend](Proof/Cov.lean) inducts from order zero. In order zero, [specialization to the diagonal](Proof/Descent.lean) proves precisely the invariant descent needed from Proposition 1.4. In positive order the proof writes each coefficient as a finite sum of terms of the form

   $$(-1)^j (X^a Y^b)_{v_j,w_i}\,S_{v\setminus j,w\setminus i}.$$

   Here the slot indices start at zero and S has one fewer input and output. The matrix coefficient of the monomial lies in A because X and Y have entries in A. The coefficient of S lies in A by induction. Thus every coefficient is in A.
4. **Lemma 1.3 and normalization.** [DirectProof.entries](Proof/V24DirectNormal.lean) uses the representation-theoretic spanning result [RationalGL.normalization](Proof/V24RepApplication.lean). [normal_of_top](Proof/Reduction.lean) now puts every integral element in the original coordinate ring. [DirectProof.closed](Proof/V24DirectHartogs.lean) transports integral closedness to the reduced image closure.
5. **Trace zero and extension.** [Scalars.product](Proof/V24ScalarProduct.lean) splits off two scalar coordinates. [Scalars.normal_down](Proof/V24ScalarFlat.lean) descends normality by faithful flatness. The extension conclusion additionally uses the codimension-two estimate for triple coincidences and [Hartogs extension](Proof/V24HartogsSLMain.lean).

The proof follows the argument of v23 up to the choice of intermediate statements. In particular, the induction establishes descent of matrix entries directly. The geometric bound uses a short affine cover for the projection in (5). The required cases of the auxiliary theorems are proved in the project or obtained from mathlib. Other conclusions of the cited papers are outside the scope of this package.

## Reproduction

Use Lean 4.37.0. The sole direct package requirement is mathlib v4.37.0 at revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The manifest records mathlib's own dependencies. All project source modules are in the archive. The file prefixes V19, V23 or V24 reflect the development history.

From the extracted project root, run the following commands.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Paper.lean
lake env lean -DwarningAsError=true Verify.lean
lake env lean -DwarningAsError=true Paths.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -j1 -DwarningAsError=true --run Counts.lean
lake env lean -j1 -DwarningAsError=true --run Replay.lean
```

- [Verify.lean](Verify.lean) checks the direct import list of every project module, rejects project axioms and follows constant dependencies from each entry point. The required declarations must occur in its proof. Nine earlier proof shortcuts are excluded. The final three `#print axioms` commands expose the complete axiom sets.
- [Paths.lean](Paths.lean) records 15 paths through proof terms and definition bodies from the normality theorem, excluding references present only in declaration signatures. See [paths.txt](paths.txt) for the paths.
- [Audit.lean](Audit.lean) checks every project declaration with logical content. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Admitted proofs fail this test.
- [Replay.lean](Replay.lean) initializes a fresh kernel environment from Lean and mathlib imports. It replays every project module in dependency order, checks declaration equality and verifies that the three entry points are present.
- [SHA256SUMS.txt](SHA256SUMS.txt) lists the hashes of the included files. On a system with GNU coreutils, run `sha256sum -c SHA256SUMS.txt` to verify the extracted files.

## Recorded checks

The entry modules and the reader's proof compiled using the pinned Lake environment with warnings treated as errors. The build reused compiled dependencies. The kernel replay checked the library declarations independently of the project's imported proof environment.

| Evidence | Scope |
| --- | --- |
| [lake.txt](lake.txt) | Toolchain, revision and the six Lake checks |
| [paper.txt](paper.txt) | The three standard axioms used by `Paper.normality` |
| [verify.txt](verify.txt) | 11,406 project declarations reachable from `Main.normality`, 20 required dependencies found and nine earlier results excluded |
| [paths.txt](paths.txt) | Fifteen witness paths obtained directly from proof and definition bodies |
| [audit.txt](audit.txt) | The 21,503 logical declarations of the library, including 16,236 theorems |
| [counts.txt](counts.txt) | The four declarations [Counts.lean](Counts.lean) found identical in the initial environment |
| [replay.txt](replay.txt) | A fresh kernel replay of all 1,378 library modules, including the three public entry points |

The axiom audit counts all 21,503 distinct logical declarations present in the project modules. Four generated lemmas are identical to declarations already present in the initial Lean and mathlib environment. The kernel added the remaining 21,499 declarations, including 16,232 theorems. The replay also checks equality on repeated declarations. Five compiler-generated executable copies of recursive functions are excluded from the logical counts. Their logical definitions are checked.

The separate reader file `Paper.lean` is checked by Lean directly. Only the library and its main entry points are counted in the replay totals. No custom mathematical axioms or admitted proofs are present.
