import Proof.V19CxNerveFree

/-!
# The augmented boundary in the projective resolution of the constant diagram
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


variable {S T : Open t}

def cut (D : Face S (d+1)) (k : ↥D.val.val) : Face S d :=
  ⟨without D.val k,Finset.Subset.trans (without_subset _ _) D.property⟩

def bd (R : Type) [CommRing R] (S : Open t) (d : ℕ) :
    FaceModule R S (d+1) →ₗ[R] FaceModule R S d :=
  build fun D => ∑ k : ↥D.val.val, sign R D.val.val k.val • gen R (cut D k)

lemma bd_gen (D : Face S (d+1)) :
    bd R S d (gen R D) = ∑ k : ↥D.val.val, sign R D.val.val k.val • gen R (cut D k) :=
  build_gen _ _

def boundary (R : Type) [CommRing R] (t d : ℕ) : free R t (d+1) ⟶ free R t d where
  app S := ModuleCat.ofHom (bd R S d)
  naturality S T e := by
    apply ModuleCat.hom_ext
    apply gen_ext
    intro D
    change bd R T d (push R _ e (gen R D)) = push R d e (bd R S d (gen R D))
    simp only [push_gen,bd_gen,map_sum,map_smul]
    rfl

def remFace (D : Face S (d+1+1)) (p : Cube.Cuts D.val) : Face S d :=
  ⟨Cube.remainder D.val p,Finset.Subset.trans (Cube.remainder_subset _ _) D.property⟩

def twice (R : Type) [CommRing R] (D : Face S (d+1+1)) (p : Cube.Cuts D.val) : FaceModule R S d :=
  (sign R D.val.val p.1.val * sign R (D.val.val.erase p.1.val) p.2.val) • gen R (remFace D p)

lemma twice_cancel (D : Face S (d+1+1)) (p : Cube.Cuts D.val) :
    twice R D p + twice R D (Cube.reverseCuts D.val p) = 0 := by
  have he : remFace D (Cube.reverseCuts D.val p) = remFace D p :=
    Subtype.ext (Cube.remainder_reverse _ _)
  rw [twice,twice,he,← add_smul]
  have hl := Finset.mem_erase.mp p.2.property
  exact (congrArg (· • gen R (remFace D p))
    (sign_pair R p.1.property hl.2 hl.1.symm)).trans (zero_smul ..)

lemma bd_bd (D : Face S (d+1+1)) : bd R S d (bd R S (d+1) (gen R D)) = 0 := by
  have h : ∑ p : Cube.Cuts D.val, twice R D p = 0 :=
    Finset.sum_ninvolution (Cube.reverseCuts D.val) (twice_cancel D)
      (fun p _ => Cube.reverseCuts_ne D.val p) (fun _ => Finset.mem_univ _)
      (Cube.reverseCuts_reverse D.val)
  rw [Fintype.sum_sigma] at h
  simp only [bd_gen,map_sum,map_smul,Finset.smul_sum,smul_smul]
  exact h

lemma boundary_boundary (R : Type) [CommRing R] (t d : ℕ) :
    boundary R t (d+1) ≫ boundary R t d = 0 := by
  apply NatTrans.ext
  funext S
  apply ModuleCat.hom_ext
  apply gen_ext
  exact fun D => bd_bd D

end IsoComm.V19.Cech.Nerve

