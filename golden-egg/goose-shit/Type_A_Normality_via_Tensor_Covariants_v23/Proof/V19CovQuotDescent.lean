import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Local descent through a surjection to a reduced scheme
-/

noncomputable section
namespace IsoComm.V19.Hilb.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {X Y Z : Scheme.{0}} (p : X ⟶ Y) [Surjective p] [QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y]

lemma epi : Epi p := by
  have : IsSchemeTheoreticallyDominant p := .of_isDominant _
  constructor
  intro W f g e
  have hb : f.base = g.base := by
    ext y
    obtain ⟨x,rfl⟩ := p.surjective y
    exact congrArg (fun t : X ⟶ W => t x) e
  apply Scheme.Hom.ext hb
  intro U
  have : Mono (p.app (g ⁻¹ᵁ U)) := ConcreteCategory.mono_of_injective _ (p.app_injective _)
  apply (cancel_mono (p.app (g ⁻¹ᵁ U))).mp
  rw [Category.assoc,p.naturality,← Category.assoc,← Scheme.Hom.comp_app,← Scheme.Hom.comp_app]
  exact (Scheme.Hom.congr_app e.symm U).symm

abbrev localCondition (p : X ⟶ Y) (f : X ⟶ Z) {U : Scheme.{0}}
    (i : U ⟶ Y) (g : U ⟶ Z) : Prop :=
  pullback.fst p i ≫ f = pullback.snd p i ≫ g

omit [Surjective p] [QuasiCompact p] [AlgebraicGeometry.IsReduced Y] in
lemma local_apply {U W : Scheme.{0}} {f : X ⟶ Z} {i : U ⟶ Y} {g : U ⟶ Z}
    (h : localCondition p f i g) (a : W ⟶ X) (b : W ⟶ U) (e : a ≫ p = b ≫ i) :
    a ≫ f = b ≫ g := by
  have w := congrArg (pullback.lift a b e ≫ ·) h
  rwa [pullback.lift_fst_assoc,pullback.lift_snd_assoc] at w

lemma compatible {U V : Scheme.{0}} {f : X ⟶ Z} {i : U ⟶ Y} {j : V ⟶ Y}
    [IsOpenImmersion i] [IsOpenImmersion j] {g : U ⟶ Z} {h : V ⟶ Z}
    (hg : localCondition p f i g) (hh : localCondition p f j h) :
    pullback.fst i j ≫ g = pullback.snd i j ≫ h := by
  let q := pullback.fst i j ≫ i
  have : AlgebraicGeometry.IsReduced (pullback i j) := isReduced_of_isOpenImmersion q
  have : Epi (pullback.snd p q) := epi _
  apply (cancel_epi (pullback.snd p q)).mp
  rw [← Category.assoc,← Category.assoc]
  refine (local_apply p hg (pullback.fst p q) _ ?_).symm.trans (local_apply p hh _ _ ?_)
  · rw [Category.assoc]
    exact pullback.condition
  · rw [Category.assoc,← pullback.condition (f:=i) (g:=j)]
    exact pullback.condition

lemma descend (f : X ⟶ Z) (A : Y.OpenCover)
    (h : ∀ i, ∃ g : A.X i ⟶ Z, localCondition p f (A.f i) g) :
    ∃! g : Y ⟶ Z, p ≫ g = f := by
  choose G hG using h
  let e := fun i j => compatible p (hG i) (hG j)
  let t := A.glueMorphisms G e
  have H : p ≫ t = f := by
    apply Scheme.Cover.hom_ext (A.pullback₁ p)
    intro i
    change pullback.fst p (A.f i) ≫ p ≫ t = pullback.fst _ _ ≫ f
    rw [← Category.assoc,pullback.condition,Category.assoc]
    rw [show A.f i ≫ t = G i from A.ι_glueMorphisms G e i]
    exact (hG i).symm
  have := epi p
  exact ⟨t,H,fun y hy => (cancel_epi p).mp (hy.trans H.symm)⟩

end IsoComm.V19.Hilb.Descent
