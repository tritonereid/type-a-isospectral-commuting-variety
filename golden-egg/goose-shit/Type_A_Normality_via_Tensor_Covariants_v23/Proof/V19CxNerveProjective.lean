import Proof.V19CxNerveFree
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Representability of compatible cochains and projectivity of the simplex terms
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


variable {S T : Open t}

def site (D : Cell t (d+1)) : Open t :=
  ⟨D.val,Finset.card_pos.mp (by rw [D.property]; exact Nat.succ_pos _)⟩

def inside (D : Face S (d+1)) : site D.val ⟶ S := homOfLE D.property

def topFace (D : Cell t (d+1)) : Face (site D) (d+1) := ⟨D,Finset.Subset.refl _⟩

abbrev Cochains (F : Diagram R t) (d : ℕ) :=
  (D : Cell t (d+1)) → F.obj (site D)

def assign (F : Diagram R t) (d : ℕ) (x : Cochains F d) : free R t (d+1) ⟶ F where
  app S := ModuleCat.ofHom (build fun D : Face S (d+1) => F.map (inside D) (x D.val))
  naturality S T e := by
    apply ModuleCat.hom_ext
    apply gen_ext
    intro D
    change build (fun E : Face T (d+1) => F.map (inside E) (x E.val))
      (push R _ e (gen R D)) =
      F.map e (build (fun E : Face S (d+1) => F.map (inside E) (x E.val)) (gen R D))
    rw [push_gen,build_gen,build_gen,← ModuleCat.comp_apply,← F.map_comp]
    rfl

lemma assign_gen (F : Diagram R t) (x : Cochains F d) (D : Face S (d+1)) :
    (assign F d x).app S (gen R D) = F.map (inside D) (x D.val) :=
  build_gen _ _

def read (F : Diagram R t) (d : ℕ) : (free R t (d+1) ⟶ F) →ₗ[R] Cochains F d where
  toFun f D := f.app (site D) (gen R (topFace D))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma read_assign (F : Diagram R t) (x : Cochains F d) : read F d (assign F d x) = x := by
  funext D
  change (assign F d x).app (site D) (gen R (topFace D)) = x D
  rw [assign_gen]
  change F.map (𝟙 (site D)) (x D) = _
  rw [F.map_id]
  rfl

lemma read_apply {F : Diagram R t} (f : free R t (d+1) ⟶ F) (D : Face S (d+1)) :
    F.map (inside D) (read F d f D.val) = f.app S (gen R D) := by
  change F.map (inside D) (f.app _ (gen R (topFace D.val))) = _
  erw [← ModuleCat.comp_apply,← f.naturality,ModuleCat.comp_apply]
  change f.app S (push R _ (inside D) (gen R (topFace D.val))) = _
  rw [push_gen]
  rfl

lemma assign_read (F : Diagram R t) (f : free R t (d+1) ⟶ F) :
    assign F d (read F d f) = f := by
  apply NatTrans.ext
  funext S
  apply ModuleCat.hom_ext
  apply gen_ext
  intro D
  exact (assign_gen _ _ D).trans (read_apply f D)

def readEquiv (F : Diagram R t) (d : ℕ) : (free R t (d+1) ⟶ F) ≃ₗ[R] Cochains F d where
  toLinearMap := read F d
  invFun := assign F d
  left_inv := assign_read F
  right_inv := read_assign F

instance (R : Type) [CommRing R] (t d : ℕ) : Projective (free R t (d+1)) where
  factors {E X} f e _ := by
    choose g hg using fun D => (ModuleCat.epi_iff_surjective (e.app (site D))).mp
      (inferInstance) (read X d f D)
    refine ⟨assign E d g, (readEquiv X d).injective ?_⟩
    funext D
    change e.app (site D) (read E d (assign E d g) D) = read X d f D
    rw [read_assign]
    exact hg D

end IsoComm.V19.Cech.Nerve

