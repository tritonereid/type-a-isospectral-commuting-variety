import Proof.V19CovPuncPoints

/-!
# Natural maps on reduced affine test objects

A natural map on reduced affine test schemes over a field can also
be evaluated on affine schemes with the structure map inferred from
their arrow to the source.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

lemma reduction_reduced (X : Scheme.{0}) :
    AlgebraicGeometry.IsReduced X.nilradical.subscheme := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _
    X.nilradical.subschemeCover.openCover).mpr
  intro U
  change X.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(X, U) ⧸ X.nilradical.ideal U)))
  rw [affine_isReduced_iff]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

lemma reduced_chart {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (i : X.affineOpenCover.I₀) : _root_.IsReduced (X.affineOpenCover.X i) :=
  (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion (X.affineOpenCover.f i))

variable {k T B : Type} [Field k] [CommRing T] [CommRing B]
    {X Y Z : OverK k}

structure Change (X Y : OverK k) where
  app (T : Type) [CommRing T] [Algebra k T] [_root_.IsReduced T] : Test X T → Test Y T
  natural {T B : Type} [CommRing T] [CommRing B] [Algebra k T] [Algebra k B]
    [_root_.IsReduced T] [_root_.IsReduced B] (p : Test X T) (f : T →ₐ[k] B) :
    app B (restrict p f) = restrict (app T p) f

lemma contra_surj [Algebra k T] [Algebra k B] (g : Global.aff B ⟶ Global.aff T)
    (h : g ≫ structureK k T = structureK k B) : ∃ f : T →ₐ[k] B, contra f = g := by
  obtain ⟨f,rfl⟩ := Spec.map_surjective g
  rw [structureK,structureK,← Spec.map_comp] at h
  have e := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  exact ⟨{ toRingHom := f.hom, commutes' := fun c => DFunLike.congr_fun e c },rfl⟩

lemma exists_algebra (g : Global.aff T ⟶ Global.aff k) :
    ∃ (_ : Algebra k T), g = structureK k T := by
  obtain ⟨f,rfl⟩ := Spec.map_surjective g
  exact ⟨f.hom.toAlgebra,rfl⟩

namespace Change

variable (φ : Change X Y) [_root_.IsReduced T] [_root_.IsReduced B]

lemma unique_output (p : Global.aff T ⟶ X.left) :
    ∃! q : Global.aff T ⟶ Y.left, ∀ [Algebra k T] (h : p ≫ X.hom = structureK k T),
      q = (φ.app T ⟨p,h⟩).val := by
  obtain ⟨a,h⟩ := exists_algebra (p ≫ X.hom)
  refine ⟨(φ.app T ⟨p,h⟩).val,?_,fun q hq => hq h⟩
  intro b e
  have eq : a = b := by
    apply Algebra.algebra_ext
    intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective (h.symm.trans e))) x
  subst b
  rfl

def run (p : Global.aff T ⟶ X.left) : Global.aff T ⟶ Y.left :=
  (φ.unique_output p).choose

lemma run_apply [Algebra k T] (p : Test X T) :
    φ.run p.val = (φ.app T p).val :=
  (φ.unique_output p.val).choose_spec.1 p.property

lemma run_w (p : Global.aff T ⟶ X.left) : φ.run p ≫ Y.hom = p ≫ X.hom := by
  obtain ⟨a,h⟩ := exists_algebra (p ≫ X.hom)
  rw [run,(φ.unique_output p).choose_spec.1 h,h]
  exact (φ.app T ⟨p,h⟩).property

lemma run_pre (p : Global.aff T ⟶ X.left) (f : Global.aff B ⟶ Global.aff T) :
    φ.run (f ≫ p) = f ≫ φ.run p := by
  obtain ⟨a,h⟩ := exists_algebra (p ≫ X.hom)
  obtain ⟨b,e⟩ := exists_algebra (f ≫ structureK k T)
  obtain ⟨g,rfl⟩ := contra_surj f e
  let P : Test X T := ⟨p,h⟩
  change φ.run (restrict P g).val = contra g ≫ φ.run P.val
  rw [run_apply,run_apply,φ.natural]
  rfl

end Change
end IsoComm.V19.Hilb.Punctual
