import Proof.V24SingleMarkSequence
import Proof.V24SingleMarkCritical
import Proof.V24SingleMarkOpenFiber
import Proof.V24SingleMarkUnion

/-!
# The one-incidence argument following (7) in Lemma 4.7

The results lie in `IsoComm.V23.SingleMark`. Throughout these modules
`n` denotes the length of the Hilbert scheme. The indices in `Fin m`
refer to the auxiliary plane points. The suffixes and prefixes
`first` and `second` refer to the two orderings of the affine product
in (6), with the auxiliary variables first and second, respectively.

* `universal_exact` is the sequence of the pulled-back universal ideal,
  the structure sheaf of the ordered correspondence, and the pulled-back
  family sheaf. `source_exact` presents the same sequence using the
  unmarked family. The chart maps in `productRead_mul` and
  `orderedRead_map` are multiplication and quotient.
* `zeroPush` and `restriction_square` identify the last two terms after
  applying the actual derived direct image, using the zero and one
  marked comparisons in `Taut`. The first term is the diagonal union
  ideal in degree zero by `onePush` and `firstOnePush`. The comparison
  of inclusions is `onePush_natural`.
* `first_fiber` and `diagonal_fiber` are distinguished triangles with
  the single-ideal transform as fiber of the restriction. The ideals
  are the vanishing ideals of the reduced diagonal unions by
  `first_union` and `Taut.single_mark`. The maps are epimorphisms
  by `first_surjective` and `surjective`.
* `mem_firstOpen` and `mem_away_single` describe the opens at arbitrary
  primes. `first_unit` and `second_unit` trivialize each unwanted
  factor over the inverse image. The direct comparison of products
  in `drop_on_open` induces `transformDrop_iso` and `firstDrop_iso`
  by derived open base change.
* `firstCalculation` and `secondCalculation` identify the restrictions
  of both full transforms to the opens inside the actual rank layer
  with the corresponding ideal sheaf in degree zero. Their fiber
  presentations are `first_open_fiber` and `second_open_fiber`.
* `first_layer` and `second_layer` place the entire mixed stratum in
  those opens for the remaining fiber dimension. `first_stalk` and
  `second_stalk` give the vanishing on local-ring modules. `critical`
  uses the dimension of the actual scheme fiber in (7).
-/
