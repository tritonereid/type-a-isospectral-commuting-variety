import Proof.V19DepthGlueCartesian
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Effective descent of modules on a determinant atlas

Take the limit of the direct images of the chart modules. Over an open
contained in chart `i`, projection to the `i`th component is an isomorphism:
for every `j`, the transition from `j` to the common intersection of `i`
and `j` is invertible on this open. No freeness assumption on the modules
is needed.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Affine.Descent.Cartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules Glued
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {d : ℕ} {C : Atlas d} (D : Cartesian C) {i j k : Patch d}

lemma arrow_gen (h : i ≤ j) (x : D.obj i) :
    (D.arrow h).app ⊤ (gen (D.obj i) x) = gen (D.obj j) (D.step h x) := by
  exact @lifted_gen (C.B i.val) (C.B j.val) C.scheme (chart C i) (chart C j)
    (CommRingCat.ofHom (C.step h)) (D.obj i) (D.obj j) (D.step h)
    (C.chart_comp h i.property j.property) (D.change h) (Diagram.openInclusion C h i.property) x

lemma block_ext (E : Cartesian C) (h : i ≤ j) {φ ψ : D.block i ⟶ E.block j}
    (he : ∀ x : D.obj i, φ.app ⊤ (gen (D.obj i) x) = ψ.app ⊤ (gen (D.obj i) x)) :
    φ = ψ :=
  @direct_ext (C.B i.val) (C.B j.val) C.scheme (chart C i) (chart C j)
    (CommRingCat.ofHom (C.step h)) (D.obj i) (E.obj j)
    (C.chart_comp h i.property j.property) (C.chart_open i.val i.property) φ ψ he

lemma arrow_refl (i : Patch d) : D.arrow (le_refl i) = 𝟙 _ := by
  refine D.block_ext D (le_refl i) ?_
  intro x
  exact (D.arrow_gen (le_refl i) x).trans (congrArg (gen (D.obj i)) (D.refl i x))

lemma arrow_trans (h : i ≤ j) (k' : j ≤ k) :
    D.arrow (h.trans k') = D.arrow h ≫ D.arrow k' := by
  refine D.block_ext D (h.trans k') ?_
  intro x
  exact (D.arrow_gen (h.trans k') x).trans
    ((congrArg (gen (D.obj k)) (D.trans h k' x).symm).trans
      ((D.arrow_gen k' (D.step h x)).symm.trans
        (congrArg ((D.arrow k').app ⊤) (D.arrow_gen h x).symm)))

private def ofArrows {A : Type*} [Category A] (F : Patch d → A)
    (g : ∀ {i j : Patch d}, i ≤ j → (F i ⟶ F j))
    (u : ∀ i, g (le_refl i) = 𝟙 _)
    (v : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k), g (h.trans h') = g h ≫ g h') :
    Patch d ⥤ A where
  obj := F
  map f := g (leOfHom f)
  map_id := u
  map_comp f e := v (leOfHom f) (leOfHom e)

private lemma ofArrows_w {A : Type*} [Category A] (F : Patch d → A)
    (g : ∀ {i j : Patch d}, i ≤ j → (F i ⟶ F j))
    (u : ∀ i, g (le_refl i) = 𝟙 _)
    (v : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k), g (h.trans h') = g h ≫ g h')
    [HasLimit (ofArrows F g u v)] (h : i ≤ j) :
    limit.π (ofArrows F g u v) i ≫ g h = limit.π (ofArrows F g u v) j :=
  limit.w (ofArrows F g u v) (homOfLE h)

def diagram : Patch d ⥤ C.scheme.Modules :=
  ofArrows D.block D.arrow D.arrow_refl D.arrow_trans

/-- The global sheaf defined by all of the compatible chart modules. -/
def glue : C.scheme.Modules := limit D.diagram

abbrev proj (i : Patch d) : D.glue ⟶ D.block i := limit.π D.diagram i

lemma proj_arrow (h : i ≤ j) : D.proj i ≫ D.arrow h = D.proj j :=
  ofArrows_w D.block D.arrow D.arrow_refl D.arrow_trans h

private def meetChart (i j : Patch d) : Patch d :=
  ⟨i.val ∪ j.val, i.property.mono Finset.subset_union_left⟩

private lemma left (i j : Patch d) : i ≤ meetChart i j := Finset.subset_union_left
private lemma right (i j : Patch d) : j ≤ meetChart i j := Finset.subset_union_right

private lemma monoMeet (i : Patch d) (h : j ≤ k) : meetChart i j ≤ meetChart i k :=
  Finset.union_subset (left i k) (h.trans (right i k))

/-- Local calculation of a limit on the intersection poset. -/
private lemma projection_iso {A : Type*} [Category A] {F : Patch d ⥤ A}
    {c : Cone F} (hc : IsLimit c) (i : Patch d)
    (h : ∀ j, IsIso (F.map (homOfLE (right i j)))) : IsIso (c.π.app i) := by
  let p (j : Patch d) : F.obj i ⟶ F.obj j :=
    F.map (homOfLE (left i j)) ≫ inv (F.map (homOfLE (right i j)))
  have hp (j : Patch d) : p j ≫ F.map (homOfLE (right i j)) =
      F.map (homOfLE (left i j)) := by
    unfold p
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  let e : Cone F :=
    { pt := F.obj i
      π := {
        app := p
        naturality := by
          intro j k f
          change 𝟙 _ ≫ p k = p j ≫ F.map f
          rw [Category.id_comp,← cancel_mono (F.map (homOfLE (right i k))),hp,
            Category.assoc,← F.map_comp]
          have he : f ≫ homOfLE (right i k) =
              homOfLE (right i j) ≫ homOfLE (monoMeet i (leOfHom f)) :=
            Subsingleton.elim _ _
          rw [he,F.map_comp,← Category.assoc,hp,← F.map_comp]
          congr 1 } }
  refine ⟨hc.lift e,?_,?_⟩
  · apply hc.hom_ext
    intro j
    rw [Category.assoc,hc.fac,Category.id_comp]
    change c.π.app i ≫ p j = c.π.app j
    rw [← cancel_mono (F.map (homOfLE (right i j))),Category.assoc,hp,c.w,c.w]
  · rw [hc.fac]
    change p i = 𝟙 _
    rw [← cancel_mono (F.map (homOfLE (right i i))),hp,Category.id_comp]

lemma proj_iso (i : Patch d) (U : C.scheme.Opens) (hU : (U : Set C.scheme) ⊆ Set.range (chart C i)) :
    IsIso ((D.proj i).app U) := by
  let E : C.scheme.Modules ⥤ Ab :=
    toPresheaf C.scheme ⋙ (CategoryTheory.evaluation _ _).obj (Opposite.op U)
  apply projection_iso (isLimitOfPreserves E (limit.isLimit D.diagram)) i
  intro j
  have := Diagram.openInclusion C (right i j) j.property
  refine @lifted_iso (C.B j.val) (C.B (meetChart i j).val) C.scheme
    (chart C j) (chart C (meetChart i j)) (CommRingCat.ofHom (C.step (right i j)))
    (D.obj j) (D.obj (meetChart i j)) (D.step (right i j))
    (C.chart_comp (right i j) j.property (meetChart i j).property) (D.change (right i j))
    (C.chart_open j.val j.property) (Diagram.openInclusion C (right i j) j.property) U ?_
  exact fun x hx => C.chart_inter i.property j.property x (hU hx.1) hx.2

def chartIso (i : Patch d) :
    D.glue.restrict (chart C i) ≅ tilde (D.obj i) := by
  have h : IsIso ((restrictFunctor (chart C i)).map (D.proj i)) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    apply D.proj_iso
    exact Set.image_subset_range _ _
  exact asIso ((restrictFunctor (chart C i)).map (D.proj i)) ≪≫
    asIso ((restrictAdjunction (chart C i)).counit.app (tilde (D.obj i)))

instance glue_qc : D.glue.IsQuasicoherent := by
  apply qc_atlas
  intro I hI
  exact ⟨_,⟨(D.chartIso ⟨I,hI⟩).symm⟩⟩

/-- The sections of the glued sheaf on a chart, with the correct scalars. -/
def sections (i : Patch d) :
    Sec (chart C i) D.glue ≃ₗ[C.B i.val] D.obj i :=
  ((moduleSpecΓFunctor.mapIso (D.chartIso i)) ≪≫ (tilde.isoTop (D.obj i)).symm).toLinearEquiv

end IsoComm.V19.Hilb.Affine.Descent.Cartesian
