import Proof.V23GeometricPresentation
import Proof.V23GeometricInjective
import Proof.V23KoszulPointBasic
import Proof.V23DetectionVanishes
import Proof.V23DetectionSection

/-! # Closed-point test objects and the affine complexes of sections -/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules IsoComm.V19.Hilb.Affine Glued Smooth External Cx
open IsoComm.V23.Detection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

def HasPoints {m : ℕ} (I : CochainComplex (Glued.base 0 m).Modules ℤ) : Prop :=
  ∀ (T : Finset (Fin (count 0 m))) (_ : T.Nonempty) (x : A T →ₐ[ℂ] ℂ),
    ∃ K : (Glued.base 0 m).Modules, coherent 0 m K ∧ Vanishes I K ∧
    ∀ (S : Finset (Fin (count 0 m))) (hS : S.Nonempty),
      Nonempty (Sec (baseMap S hS) K ≃ₗ[A S] IsoComm.V23.Pair.Point.homology S x)

variable {X : Scheme.{0}} {R : CommRingCat.{0}} (a : Spec R ⟶ X)
    [IsOpenImmersion a]

abbrev chartFunctor : X.Modules ⥤ ModuleCat.{0} R := restrictFunctor a ⋙ moduleSpecΓFunctor

abbrev secComplex (I : CochainComplex X.Modules ℤ) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  ((chartFunctor a).mapHomologicalComplex _).obj I

lemma secComplex_injective (I : CochainComplex X.Modules ℤ) [∀ i, Injective (I.X i)]
    (i : ℤ) : Injective ((secComplex a I).X i) :=
  sec_injective a (I.X i)

lemma secComplex_bounded (I : CochainComplex X.Modules ℤ) (b : ℤ) [I.IsStrictlyGE b] :
    (secComplex a I).IsStrictlyGE b := by
  infer_instance

variable {K N : X.Modules}

lemma chart_surjective [K.IsQuasicoherent] [Injective N] :
    Function.Surjective (fun f : K ⟶ N => (chartFunctor a).map f) := by
  intro g
  obtain ⟨h,hh⟩ := Local.top_surjective (A:=K.restrict a) (B:=N.restrict a) g.hom
  obtain ⟨f,rfl⟩ := Local.extend_open a h
  exact ⟨f,ModuleCat.hom_ext hh⟩

lemma chart_vanishes (I : CochainComplex X.Modules ℤ) [∀ i, Injective (I.X i)]
    [K.IsQuasicoherent] (hk : Vanishes I K)
    (h : ∀ (i : ℤ) (f : K ⟶ I.X i), (chartFunctor a).map f = 0 → f = 0) :
    Vanishes (secComplex a I) (Sec a K) := by
  intro i f hf
  obtain ⟨f,rfl⟩ := chart_surjective (K:=K) (N:=I.X i) a f
  have e : f ≫ I.d i (i+1) = 0 := h (i+1) _ (by rw [Functor.map_comp]; exact hf)
  obtain ⟨g,rfl⟩ := hk i f e
  exact ⟨(chartFunctor a).map g,((chartFunctor a).map_comp _ _).symm⟩

end IsoComm.V19.Hilb.Geometric
