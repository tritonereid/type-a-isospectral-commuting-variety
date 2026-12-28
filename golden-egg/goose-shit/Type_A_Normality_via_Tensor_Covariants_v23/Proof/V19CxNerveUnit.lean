import Proof.V19CxNerveFree

/-!
# Identification of the degree zero augmentation with the constant diagram
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


def const (R : Type) [CommRing R] (t : ℕ) : Diagram R t :=
  (Functor.const (Open t)).obj (ModuleCat.of R R)

def empty (S : Open t) : Face S 0 := ⟨⟨∅,rfl⟩,Finset.empty_subset _⟩

lemma eq_empty {S : Open t} (D : Face S 0) : D = empty S :=
  Subtype.ext (Subtype.ext (Finset.card_eq_zero.mp D.val.property))

def unit (R : Type) [CommRing R] (S : Open t) : FaceModule R S 0 ≃ₗ[R] R where
  toLinearMap := build fun _ => 1
  invFun r := r • gen R (empty S)
  left_inv := by
    let g : R →ₗ[R] FaceModule R S 0 := (LinearMap.id : R →ₗ[R] R).smulRight (gen R (empty S))
    suffices h : g.comp (build fun _ => 1) = LinearMap.id from fun x => DFunLike.congr_fun h x
    apply gen_ext
    intro D
    rw [LinearMap.comp_apply,build_gen,eq_empty D]
    exact one_smul R _
  right_inv := by
    intro r
    change build (fun _ => (1:R)) (r • gen R (empty S)) = r
    rw [map_smul,build_gen,smul_eq_mul,mul_one]

lemma unit_gen (R : Type) [CommRing R] {S : Open t} (D : Face S 0) :
    unit R S (gen R D) = 1 := build_gen _ _

def constIso (R : Type) [CommRing R] (t : ℕ) : free R t 0 ≅ const R t :=
  NatIso.ofComponents (fun S => (unit R S).toModuleIso) (by
    intro S T e
    apply ModuleCat.hom_ext
    apply gen_ext
    intro D
    change unit R T (push R _ e (gen R D)) = unit R S (gen R D)
    rw [push_gen,unit_gen,unit_gen])

end IsoComm.V19.Cech.Nerve

