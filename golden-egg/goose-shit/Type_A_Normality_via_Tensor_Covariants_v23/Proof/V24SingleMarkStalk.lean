import Proof.V23Stalk
import Proof.V23GeometricAffineWide

/-!
# Testing a sheaf map at a point of an affine chart

For a monomorphism on sections it is enough to clear a denominator
outside the prime at each point. Via quasicoherence the resulting
localized map is the actual stalk map.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open AlgebraicGeometry CategoryTheory Scheme.Modules IsoComm.V23.Affine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 260000

section Local

variable {B : CommRingCat.{0}} {M N : ModuleCat.{0} B} (p : PrimeSpectrum B)
  (f : M ⟶ N) (hf : Function.Injective f)
  (lift : ∀ y : N, ∃ u ∈ p.asIdeal.primeCompl, ∃ x : M, f x = u • y)

include hf lift

lemma local_bijective : Function.Bijective (LocalizedModule.map p.asIdeal.primeCompl f.hom) := by
  constructor
  · intro x y h
    induction x using LocalizedModule.induction_on with
    | _ x s =>
      induction y using LocalizedModule.induction_on with
      | _ y t =>
        rw [LocalizedModule.map_mk,LocalizedModule.map_mk,LocalizedModule.mk_eq] at h
        obtain ⟨u,hu⟩ := h
        refine LocalizedModule.mk_eq.mpr ⟨u,hf ?_⟩
        change f.hom _ = f.hom _
        simp only [Submonoid.smul_def]
        rw [map_smul f.hom u.val,map_smul f.hom u.val,map_smul f.hom t.val,map_smul f.hom s.val]
        exact hu
  · intro y
    induction y using LocalizedModule.induction_on with
    | _ y t =>
      obtain ⟨u,hu,x,hx⟩ := lift y
      let v : p.asIdeal.primeCompl := ⟨u,hu⟩
      refine ⟨LocalizedModule.mk x (v * t),?_⟩
      rw [LocalizedModule.map_mk,hx]
      exact LocalizedModule.mk_cancel_common_left v t y

lemma iso_tilde_stalk : IsIso ((atPrime p).map (tilde.map f)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  obtain ⟨hi,hs⟩ := local_bijective p f hf lift
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := (toGerms p M).surjective x
    obtain ⟨y,rfl⟩ := (toGerms p M).surjective y
    rw [toGerms_map,toGerms_map] at h
    exact congrArg _ (hi ((toGerms p N).injective h))
  · intro y
    obtain ⟨y,rfl⟩ := (toGerms p N).surjective y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨_,toGerms_map p f x⟩

end Local

abbrev stalk {X : Scheme.{0}} (x : X) := toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor _ x

lemma transport {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (e : F ≅ G) {M N : C} (f : M ⟶ N) (h : IsIso (F.map f)) : IsIso (G.map f) := by
  rw [← NatIso.naturality_2 e.symm f]
  infer_instance

lemma at_chart {B : CommRingCat.{0}} (p : PrimeSpectrum B)
    {M N : (Spec B).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) (hf : Function.Injective (moduleSpecΓFunctor.map f))
    (lift : ∀ y : moduleSpecΓFunctor.obj N, ∃ u ∈ p.asIdeal.primeCompl,
      ∃ x, (moduleSpecΓFunctor.map f) x = u • y) :
    IsIso ((stalk (X := Spec B) p).map f) := by
  have := iso_tilde_stalk p (moduleSpecΓFunctor.map f) hf lift
  have h : (tilde.functor B).map (moduleSpecΓFunctor.map f) ≫ N.fromTildeΓ =
      M.fromTildeΓ ≫ f := fromTildeΓNatTrans.naturality f
  have w := congrArg (atPrime p).map h
  rw [Functor.map_comp,Functor.map_comp] at w
  have : IsIso ((atPrime p).map ((tilde.functor B).map (moduleSpecΓFunctor.map f))) := this
  exact IsIso.of_isIso_fac_left w.symm

lemma of_stalks {X : Scheme.{0}} {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ x : X, IsIso ((stalk x).map f)) : IsIso f := by
  let F := SheafOfModules.toSheaf.{0} X.ringCatSheaf
  rw [← isIso_iff_of_reflects_iso _ F, TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  exact h

lemma on_open {X : Scheme.{0}} {M N : X.Modules} (V : X.Opens) (f : M ⟶ N)
    (h : ∀ x ∈ V, IsIso ((stalk x).map f)) : IsIso ((restrictFunctor V.ι).map f) :=
  of_stalks _ fun x => transport (restrictStalkNatIso V.ι x).symm f (h _ x.property)


end IsoComm.V23.SingleMark
