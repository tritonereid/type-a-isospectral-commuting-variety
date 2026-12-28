import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# A criterion for identifying the reduction of a scheme

A surjective closed immersion from a reduced scheme factors as an
isomorphism onto the closed subscheme cut out by the nilradical.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Symmetric
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [AlgebraicGeometry.IsReduced X]
    [IsClosedImmersion i] [Surjective i]

lemma ker_reduced : i.ker = Y.nilradical := by
  have hr : i.ker.radical = i.ker := by
    ext U : 2
    rw [radical_ideal,Scheme.Hom.ker_apply,RingHom.ker_eq_comap_bot,← Ideal.comap_radical,
      Ideal.radical_eq_iff.mpr Ideal.isRadical_bot]
  have hs : i.ker.support = ⊤ := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.support_ker,Set.range_eq_univ.mpr i.surjective,closure_univ]
    rfl
  rw [← hr,← vanishingIdeal_support,hs,vanishingIdeal_top]

lemma cutout : Y.nilradical.subschemeι.ker = i.ker := by
  rw [ker_subschemeι,ker_reduced]

def reducedIso : X ≅ Y.nilradical.subscheme := by
  let e := IsClosedImmersion.lift Y.nilradical.subschemeι i (cutout i).le
  have : IsIso e := IsClosedImmersion.isIso_lift _ _ (cutout i)
  exact asIso e

@[reassoc] lemma reducedIso_ι :
    (reducedIso i).hom ≫ Y.nilradical.subschemeι = i :=
  IsClosedImmersion.lift_fac _ _ _

end IsoComm.V19.Hilb.Symmetric
