import Proof.V19CovPuncMain

/-! # Reduction over a fixed scheme

We work with actual scheme-theoretic pullbacks. The reduction of such a
pullback is unchanged if the source of one leg is first replaced by a
surjective closed immersion from a reduced scheme.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 90000
variable {k : Type} [Field k]

variable {A X Y Z : Scheme.{0}}

/-- The reduction of a scheme with its given structure morphism. -/
abbrev reduceOver (s : X ⟶ A) : Over A :=
  Over.mk (X.nilradical.subschemeι ≫ s)

abbrev fiberOver (a : A ⟶ Z) (f : X ⟶ Z) : Over A :=
  reduceOver (pullback.fst a f)

lemma reduceOver_reduced (s : X ⟶ A) :
    AlgebraicGeometry.IsReduced (reduceOver s).left :=
  reduction_reduced X

/-- An isomorphism over the base induces one of the reductions. -/
def reduceOverIso {s : X ⟶ A} {t : Y ⟶ A} (e : X ≅ Y) (hw : e.hom ≫ t = s) :
    reduceOver s ≅ reduceOver t := by
  have : AlgebraicGeometry.IsReduced X.nilradical.subscheme := reduction_reduced _
  have : AlgebraicGeometry.IsReduced Y.nilradical.subscheme := reduction_reduced _
  have : AlgebraicGeometry.IsReduced (reduceOver s).left := reduceOver_reduced s
  have : AlgebraicGeometry.IsReduced (reduceOver t).left := reduceOver_reduced t
  refine Over.isoMk ⟨redLift (X:=X.nilradical.subscheme) (X.nilradical.subschemeι ≫ e.hom),
    redLift (X:=Y.nilradical.subscheme) (Y.nilradical.subschemeι ≫ e.inv),?_,?_⟩ ?_
  · apply (cancel_mono X.nilradical.subschemeι).mp
    rw [Category.assoc,redLift_fac,redLift_fac_assoc,Category.assoc,e.hom_inv_id,Category.comp_id,
      Category.id_comp]
  · apply (cancel_mono Y.nilradical.subschemeι).mp
    rw [Category.assoc,redLift_fac,redLift_fac_assoc,Category.assoc,e.inv_hom_id,Category.comp_id,
      Category.id_comp]
  · change redLift (X:=X.nilradical.subscheme) (X.nilradical.subschemeι ≫ e.hom) ≫ Y.nilradical.subschemeι ≫ t = X.nilradical.subschemeι ≫ s
    rw [redLift_fac_assoc,Category.assoc,hw]

/-- The first projection of a reduced fiber product. -/
abbrev fiberFst (a : A ⟶ Z) (f : X ⟶ Z) := (fiberOver a f).hom

/-- The second projection of a reduced fiber product. -/
abbrev fiberSnd (a : A ⟶ Z) (f : X ⟶ Z) :=
  (pullback a f).nilradical.subschemeι ≫ pullback.snd a f

@[reassoc] lemma fiber_condition (a : A ⟶ Z) (f : X ⟶ Z) :
    fiberFst a f ≫ a = fiberSnd a f ≫ f := by
  change ((pullback a f).nilradical.subschemeι ≫ pullback.fst a f) ≫ a =
    ((pullback a f).nilradical.subschemeι ≫ pullback.snd a f) ≫ f
  rw [Category.assoc,Category.assoc,pullback.condition]

lemma fiber_ext {W : Scheme.{0}} {a : A ⟶ Z} {f : X ⟶ Z}
    {u v : W ⟶ (fiberOver a f).left}
    (h₁ : u ≫ fiberFst a f = v ≫ fiberFst a f)
    (h₂ : u ≫ fiberSnd a f = v ≫ fiberSnd a f) : u = v := by
  apply (cancel_mono (pullback a f).nilradical.subschemeι).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact h₁
  · rw [Category.assoc,Category.assoc]
    exact h₂

variable {W : Scheme.{0}} [AlgebraicGeometry.IsReduced W]

def liftFiber {a : A ⟶ Z} {f : X ⟶ Z} (u : W ⟶ A) (v : W ⟶ X) (h : u ≫ a = v ≫ f) :
    W ⟶ (fiberOver a f).left := redLift (pullback.lift u v h)

@[reassoc] lemma liftFiber_fst {a : A ⟶ Z} {f : X ⟶ Z} (u : W ⟶ A) (v : W ⟶ X)
    (h : u ≫ a = v ≫ f) : liftFiber u v h ≫ fiberFst a f = u := by
  change redLift (pullback.lift u v h) ≫ (pullback a f).nilradical.subschemeι ≫ pullback.fst a f = u
  rw [redLift_fac_assoc,pullback.lift_fst]

@[reassoc] lemma liftFiber_snd {a : A ⟶ Z} {f : X ⟶ Z} (u : W ⟶ A) (v : W ⟶ X)
    (h : u ≫ a = v ≫ f) : liftFiber u v h ≫ fiberSnd a f = v := by
  rw [liftFiber,fiberSnd,redLift_fac_assoc,pullback.lift_snd]

end IsoComm.V19.Hilb.Punctual
