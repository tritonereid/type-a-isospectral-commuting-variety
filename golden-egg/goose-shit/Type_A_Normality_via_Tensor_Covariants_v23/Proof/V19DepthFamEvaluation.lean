import Proof.V19DepthFamFunctor

/-! # The spectator evaluation ideals on arbitrary affine test schemes -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

set_option backward.isDefEq.respectTransparency.types false

def Family.atMark (P : Family n T) (i : Fin n) : Plane T →+* T :=
  MvPolynomial.eval ![P.x i,P.y i]

def Family.incident (P : Family n T) (i : Fin n) : Ideal T :=
  P.I.map (P.atMark i)

lemma Family.atMark_map (P : Family n T) (i : Fin n) (g : T →ₐ[ℂ] B) :
    ((P.push g).atMark i).comp (pm g) = g.toRingHom.comp (P.atMark i) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,RingHom.comp_apply,pm,map_C,atMark,atMark,eval_C,eval_C]
  · intro k
    rw [RingHom.comp_apply,RingHom.comp_apply,pm,map_X,atMark,atMark,eval_X,eval_X]
    fin_cases k <;> rfl

lemma Family.incident_map (P : Family n T) (i : Fin n) (g : T →ₐ[ℂ] B) :
    (P.incident i).map g.toRingHom = (P.push g).incident i := by
  change (P.I.map _).map _ = (P.I.map (pm g)).map ((P.push g).atMark i)
  rw [Ideal.map_map,Ideal.map_map,atMark_map]

abbrev scalarOf {R : CommRingCat.{0}} (f : Spec R ⟶ Glued.base n m) : Algebra ℂ R :=
  (Spec.preimage (f ≫ Glued.structureMap n m)).hom.toAlgebra

lemma scalar_eq (f : aff T ⟶ Glued.base n m) (h : f ≫ Glued.structureMap n m = scal T) :
    scalarOf f = (inferInstance : Algebra ℂ T) := by
  apply Algebra.algebra_ext
  intro c
  change (Spec.preimage (f ≫ Glued.structureMap n m)).hom c = _
  rw [h,scal,Spec.preimage_map]
  rfl

def testPoint {R : CommRingCat.{0}} (f : Spec R ⟶ Glued.base n m) :
    let := scalarOf f
    Points n m R := by
  let := scalarOf f
  exact ⟨f,(Spec.map_preimage _).symm⟩

def incidenceOn (i : Fin n) (R : CommRingCat.{0}) (f : Spec R ⟶ Glued.base n m) :
    Ideal R :=
  let := scalarOf f
  (classify n m R (testPoint f)).val.incident i

lemma incidence_at (i : Fin n) (F : Points n m T) :
    incidenceOn i (.of T) F.val = (classify n m T F).val.incident i := by
  rcases F with ⟨f,h⟩
  have e := scalar_eq f h
  cases e
  rfl

lemma incidence_map (i : Fin n) {R S : CommRingCat.{0}} (f : Spec R ⟶ Glued.base n m)
    (g : R ⟶ S) :
    (incidenceOn i R f).map g.hom = incidenceOn i S (Spec.map g ≫ f) := by
  let := scalarOf f
  let := scalarOf (Spec.map g ≫ f)
  have e : Spec.map g ≫ scal R = scal S := by
    rw [← (testPoint f).property]
    exact (Category.assoc _ _ _).symm.trans (testPoint (Spec.map g ≫ f)).property
  obtain ⟨u,hu⟩ := contra_surj (Spec.map g) e
  have hg : g.hom = u.toRingHom := congrArg CommRingCat.Hom.hom (Spec.map_injective hu.symm)
  have e' : pull (testPoint f) u = testPoint (Spec.map g ≫ f) :=
    Subtype.ext (congrArg (· ≫ f) hu)
  change ((classify n m R (testPoint f)).val.incident i).map g.hom =
    (classify n m S (testPoint (Spec.map g ≫ f))).val.incident i
  rw [hg,Family.incident_map,← classify_natural,e']

def incidence (m : ℕ) (i : Fin n) : TestIdeal (Glued.base n m) where
  atTest := incidenceOn i
  map := incidence_map i

end Global
end IsoComm.V19.Hilb.Frame

