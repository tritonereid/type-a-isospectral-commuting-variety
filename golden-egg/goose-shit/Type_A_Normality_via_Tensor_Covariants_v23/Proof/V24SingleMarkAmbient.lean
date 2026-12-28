import Proof.V24SingleMarkOrdered
import Proof.V24TautLocus

/-!
# The sequence of the reduced union of diagonals

The middle term is the structure sheaf of the full affine product.
The right arrow is induced by the quotient map of rings. Its target
is the associated sheaf of the coordinate ring determined by the
vanishing ideal in `Taut.single_mark`.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

section Ideal

variable {B : CommRingCat.{0}} (I : Ideal B)

def ringRow : ShortComplex (ModuleCat.{0} B) :=
  ShortComplex.mk (ModuleCat.ofHom I.subtype) (ModuleCat.ofHom I.mkQ)
    (ModuleCat.hom_ext (LinearMap.ext fun x => (Ideal.Quotient.eq_zero_iff_mem).mpr x.property))

lemma ringRow_exact : (ringRow I).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
      (LinearMap.exact_subtype_mkQ I))
    ((ModuleCat.mono_iff_injective _).mpr I.injective_subtype)
    ((ModuleCat.epi_iff_surjective _).mpr I.mkQ_surjective)

abbrev affineRow := (ringRow I).map (tilde.functor B)

lemma affineRow_exact : (affineRow I).ShortExact :=
  (ringRow_exact I).map_of_exact (tilde.functor B)

end Ideal

abbrev target (n : ℕ) (i : Fin m) :=
  affineRow (B := targetRing n m) (graphIdeal n {i})

abbrev diagonalIdeal (n : ℕ) (i : Fin m) :=
  (tilde.functor (targetRing n m)).obj (ModuleCat.of (R n m) (graphIdeal n {i}))

abbrev ambient (n m : ℕ) : (Spec (targetRing n m)).Modules :=
  SheafOfModules.unit.{0} (Spec (targetRing n m)).ringCatSheaf

abbrev diagonalInclusion (n : ℕ) (i : Fin m) : diagonalIdeal n i ⟶ ambient n m :=
  (target n i).f

abbrev restrictDiagonal (n : ℕ) (i : Fin m) : ambient n m ⟶ polygraph n {i} :=
  (target n i).g

theorem target_exact (n : ℕ) (i : Fin m) : (target n i).ShortExact :=
  affineRow_exact (B := targetRing n m) (graphIdeal n {i})

theorem surjective (n : ℕ) (i : Fin m) : Epi (restrictDiagonal n i) :=
  (target_exact n i).epi_g


end IsoComm.V23.SingleMark
