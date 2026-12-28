import Proof.V19CovPuncClassify

/-!
# Reduced scheme fibres and their test points
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

lemma le_kernel {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X] (g : X ⟶ Y) :
    Y.nilradical ≤ g.ker := by
  apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
  intro V x hx
  change x ∈ (⊥ : Ideal Γ(Y, V)).radical at hx
  exact IsNilpotent.eq_zero ((mem_nilradical.mp hx).map (g.app V).hom)

def redLift {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X] (g : X ⟶ Y) :
    X ⟶ Y.nilradical.subscheme :=
  IsClosedImmersion.lift _ g
    (by rw [Scheme.IdealSheafData.ker_subschemeι]; exact le_kernel g)

@[reassoc] lemma redLift_fac {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X] (g : X ⟶ Y) :
    redLift g ≫ Y.nilradical.subschemeι = g := IsClosedImmersion.lift_fac _ _ _

variable {n m : ℕ} {k T B : Type} [Field k] [CommRing T] [CommRing B]
    [Algebra k T] [Algebra k B]

abbrev OverK (k : Type) [Field k] := Over (Global.aff k)

abbrev structureK (k T : Type) [Field k] [CommRing T] [Algebra k T] :
    Global.aff T ⟶ Global.aff k :=
  Spec.map (CommRingCat.ofHom (algebraMap k T))

abbrev Test (X : OverK k) (T : Type) [CommRing T] [Algebra k T] :=
  {g : Global.aff T ⟶ X.left // g ≫ X.hom = structureK k T}

abbrev contra (f : T →ₐ[k] B) : Global.aff B ⟶ Global.aff T :=
  Spec.map (CommRingCat.ofHom f.toRingHom)

@[reassoc] lemma contra_k (f : T →ₐ[k] B) : contra f ≫ structureK k T = structureK k B := by
  rw [contra,structureK,structureK,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun x => f.commutes x)))

def restrict {X : OverK k} (g : Test X T) (f : T →ₐ[k] B) : Test X B :=
  ⟨contra f ≫ g.val, by rw [Category.assoc,g.property,contra_k]⟩

variable [Algebra ℂ k] (u : R n m →ₐ[ℂ] k)

abbrev raw := pullback (Global.contramap u) (Glued.pr₂ n m)

abbrev reduced : OverK k :=
  Over.mk ((raw u).nilradical.subschemeι ≫ pullback.fst _ _)

abbrev forgetTest : (reduced u).left ⟶ Glued.ordered n m :=
  (raw u).nilradical.subschemeι ≫ pullback.snd _ _

@[reassoc] lemma forgetTest_pr₂ :
    forgetTest u ≫ Glued.pr₂ n m = (reduced u).hom ≫ Global.contramap u := by
  change (_ ≫ pullback.snd _ _) ≫ _ = (_ ≫ pullback.fst _ _) ≫ _
  rw [Category.assoc,Category.assoc,pullback.condition]

lemma pr₁_structure (n m : ℕ) :
    Glued.pr₁ n m ≫ Glued.structureMap n m = Glued.pr₂ n m ≫ Global.scal (R n m) := by
  apply (Glued.uAtlas n m).hom_ext
  intro S hS
  change Glued.orderedMap S hS ≫ _ = Glued.orderedMap S hS ≫ _
  rw [Glued.orderedMap_pr₁_assoc,Glued.orderedMap_pr₂_assoc,Glued.baseMap_structureMap,
    Glued.forgetOrder,Glued.scalar,Glued.support,Global.scal,← Spec.map_comp,← Spec.map_comp]
  rfl

end IsoComm.V19.Hilb.Punctual
