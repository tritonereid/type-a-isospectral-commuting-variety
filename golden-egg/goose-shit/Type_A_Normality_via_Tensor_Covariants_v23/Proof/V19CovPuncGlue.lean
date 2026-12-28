import Proof.V19CovPuncChange

/-!
# Gluing natural maps on reduced test algebras
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

lemma spec_ext {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X] {f g : X ⟶ Y}
    (h : ∀ (T : Type) [CommRing T] [_root_.IsReduced T] (p : Global.aff T ⟶ X),
      p ≫ f = p ≫ g) : f = g := by
  apply X.affineOpenCover.openCover.hom_ext
  intro i
  change X.affineOpenCover.I₀ at i
  exact @h (X.affineOpenCover.X i) _ (reduced_chart i) (X.affineOpenCover.f i)

namespace Change

variable {k T B : Type} [Field k] [CommRing T] [CommRing B]
    {X Y Z : OverK k} (φ : Change X Y)

lemma overlap {W : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    [_root_.IsReduced T] [_root_.IsReduced B]
    (u : W ⟶ Global.aff T) (v : W ⟶ Global.aff B)
    (p : Global.aff T ⟶ X.left) (q : Global.aff B ⟶ X.left) (e : u ≫ p = v ≫ q) :
    u ≫ φ.run p = v ≫ φ.run q := by
  apply spec_ext
  intro D _ _ z
  rw [← Category.assoc,← Category.assoc,← run_pre,← run_pre,Category.assoc,Category.assoc,e]

variable [AlgebraicGeometry.IsReduced X.left]

def localMap (i : X.left.affineOpenCover.I₀) :
    Spec (X.left.affineOpenCover.X i) ⟶ Y.left :=
  haveI := reduced_chart i
  φ.run (T:=X.left.affineOpenCover.X i) (X.left.affineOpenCover.f i)

lemma local_match (i j : X.left.affineOpenCover.I₀) :
    pullback.fst (X.left.affineOpenCover.f i) (X.left.affineOpenCover.f j) ≫ φ.localMap i =
      pullback.snd _ _ ≫ φ.localMap j := by
  have := reduced_chart i
  have := reduced_chart j
  have : AlgebraicGeometry.IsReduced
      (pullback (X.left.affineOpenCover.f i) (X.left.affineOpenCover.f j)) :=
    isReduced_of_isOpenImmersion (pullback.fst _ _)
  exact φ.overlap (T:=X.left.affineOpenCover.X i) (B:=X.left.affineOpenCover.X j)
    _ _ _ _ pullback.condition

def glued : X.left ⟶ Y.left :=
  X.left.affineOpenCover.openCover.glueMorphisms φ.localMap φ.local_match

lemma local_glued (i : X.left.affineOpenCover.I₀) :
    X.left.affineOpenCover.f i ≫ φ.glued = φ.localMap i :=
  X.left.affineOpenCover.openCover.ι_glueMorphisms _ _ _

lemma glued_w : φ.glued ≫ Y.hom = X.hom := by
  apply X.left.affineOpenCover.openCover.hom_ext
  intro i
  change X.left.affineOpenCover.I₀ at i
  have := reduced_chart i
  change X.left.affineOpenCover.f i ≫ _ = _
  rw [← Category.assoc,local_glued]
  exact φ.run_w (T:=X.left.affineOpenCover.X i) _

def morphism : X ⟶ Y := Over.homMk φ.glued φ.glued_w

lemma realizes [_root_.IsReduced T] (p : Global.aff T ⟶ X.left) :
    p ≫ φ.morphism.left = φ.run p := by
  let A := X.left.affineOpenCover
  apply Scheme.Cover.hom_ext (A.openCover.pullback₁ p)
  intro i
  change X.left.affineOpenCover.I₀ at i
  have := reduced_chart (X:=X.left) i
  have : AlgebraicGeometry.IsReduced (pullback p (A.f i)) :=
    isReduced_of_isOpenImmersion (pullback.fst _ _)
  change pullback.fst p (A.f i) ≫ p ≫ φ.glued = pullback.fst _ _ ≫ φ.run p
  rw [← Category.assoc,pullback.condition,Category.assoc]
  rw [show A.f i ≫ φ.glued = φ.localMap i from φ.local_glued i]
  exact φ.overlap (T:=A.X i) (B:=T) _ _ _ _ pullback.condition.symm

lemma realizes_apply [Algebra k T] [_root_.IsReduced T] (p : Test X T) :
    p.val ≫ φ.morphism.left = (φ.app T p).val := by rw [realizes,run_apply]

lemma comp_id [AlgebraicGeometry.IsReduced Y.left] (ψ : Change Y X)
    (h : ∀ (T : Type) [CommRing T] [Algebra k T] [_root_.IsReduced T]
      (p : Test X T), ψ.app T (φ.app T p) = p) :
    φ.morphism ≫ ψ.morphism = 𝟙 X := by
  apply Over.OverMorphism.ext
  apply spec_ext
  intro D _ _ z
  obtain ⟨a,e⟩ := exists_algebra (z ≫ X.hom)
  let p : Test X D := ⟨z,e⟩
  change p.val ≫ φ.morphism.left ≫ ψ.morphism.left = p.val ≫ 𝟙 _
  rw [← Category.assoc,realizes_apply,realizes_apply,h,Category.comp_id]

end Change
end IsoComm.V19.Hilb.Punctual
