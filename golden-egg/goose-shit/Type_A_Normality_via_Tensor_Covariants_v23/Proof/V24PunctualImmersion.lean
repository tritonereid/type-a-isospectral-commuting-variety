import Proof.V24PunctualReduction

/-! # Base change of a surjective closed immersion after reduction -/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 150000
variable {k : Type} [Field k]
variable {A X Y Z : Scheme.{0}}

/-- A reduced test scheme admits a unique lift through a reduction. -/
def throughReduction (i : X ⟶ Y) [AlgebraicGeometry.IsReduced X] [IsClosedImmersion i]
    [Surjective i] {W : Scheme.{0}} [AlgebraicGeometry.IsReduced W] (g : W ⟶ Y) : W ⟶ X :=
  IsClosedImmersion.lift i g (by rw [Symmetric.ker_reduced]; exact le_kernel g)

@[reassoc] lemma throughReduction_fac (i : X ⟶ Y) [AlgebraicGeometry.IsReduced X]
    [IsClosedImmersion i] [Surjective i] {W : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (g : W ⟶ Y) : throughReduction i g ≫ i = g :=
  IsClosedImmersion.lift_fac _ _ _

/-- Base change followed by reduction only sees the reduced source.
This holds even if the scheme-theoretic pullback has nilpotents. -/
def fiberReplace (a : A ⟶ Z) (i : X ⟶ Y) [AlgebraicGeometry.IsReduced X]
    [IsClosedImmersion i] [Surjective i] (f : Y ⟶ Z) :
    fiberOver a (i ≫ f) ≅ fiberOver a f := by
  have : AlgebraicGeometry.IsReduced (fiberOver a (i ≫ f)).left := reduceOver_reduced (pullback.fst a (i ≫ f))
  have : AlgebraicGeometry.IsReduced (fiberOver a f).left := reduceOver_reduced (pullback.fst a f)
  have : AlgebraicGeometry.IsReduced (pullback a f).nilradical.subscheme := reduction_reduced _
  have : AlgebraicGeometry.IsReduced (pullback a (i ≫ f)).nilradical.subscheme :=
    reduction_reduced _
  have h₁ : fiberFst a (i ≫ f) ≫ a = (fiberSnd a (i ≫ f) ≫ i) ≫ f := by
    exact (fiber_condition a (i ≫ f)).trans (Category.assoc _ _ _).symm
  have h₂ : fiberFst a f ≫ a = throughReduction i (fiberSnd a f) ≫ i ≫ f := by
    rw [throughReduction_fac_assoc,fiber_condition]
  refine Over.isoMk ⟨liftFiber (fiberFst a (i ≫ f)) (fiberSnd a (i ≫ f) ≫ i) h₁,
    liftFiber (fiberFst a f) (throughReduction i (fiberSnd a f)) h₂,?_,?_⟩ (liftFiber_fst _ _ h₁)
  · apply fiber_ext
    · rw [Category.assoc,liftFiber_fst,liftFiber_fst,Category.id_comp]
    · apply (cancel_mono i).mp
      rw [Category.assoc _ _ (fiberSnd a (i ≫ f)),liftFiber_snd,Category.assoc,
        throughReduction_fac,liftFiber_snd,Category.id_comp]
  · apply fiber_ext
    · rw [Category.assoc,liftFiber_fst,liftFiber_fst,Category.id_comp]
    · rw [Category.assoc,liftFiber_snd,← Category.assoc,liftFiber_snd,throughReduction_fac,
        Category.id_comp]

end IsoComm.V19.Hilb.Punctual
