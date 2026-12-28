import Proof.V19Cech
import Mathlib.Algebra.Homology.LinearYonedaObj
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Free diagrams on intersections of a finite affine cover
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


abbrev Open (t : ℕ) := {S : Finset (Fin t) // S.Nonempty}
abbrev Diagram (R : Type) [CommRing R] (t : ℕ) := Open t ⥤ ModuleCat.{0} R

abbrev Face (S : Open t) (d : ℕ) := {D : Cell t d // D.val ⊆ S.val}

abbrev FaceModule (R : Type) [CommRing R] (S : Open t) (d : ℕ) := Face S d →₀ R

variable {S T V : Open t}

def gen (R : Type) [CommRing R] (D : Face S d) : FaceModule R S d :=
  Finsupp.single D 1

def build {M : Type} [AddCommGroup M] [Module R M] (u : Face S d → M) :
    FaceModule R S d →ₗ[R] M := Finsupp.linearCombination R u

lemma build_gen {M : Type} [AddCommGroup M] [Module R M] (u : Face S d → M) (D : Face S d) :
    build u (gen R D) = u D := by
  rw [build,gen,Finsupp.linearCombination_single,one_smul]

lemma gen_ext {M : Type} [AddCommGroup M] [Module R M] {f g : FaceModule R S d →ₗ[R] M}
    (h : ∀ D, f (gen R D) = g (gen R D)) : f = g := by
  apply Finsupp.lhom_ext
  intro D c
  have he : Finsupp.single D c = c • gen R D := by rw [gen,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul,h]

def forward (e : S ⟶ T) (D : Face S d) : Face T d :=
  ⟨D.val,Finset.Subset.trans D.property (leOfHom e)⟩

def push (R : Type) [CommRing R] (d : ℕ) (e : S ⟶ T) : FaceModule R S d →ₗ[R] FaceModule R T d :=
  build fun D => gen R (forward e D)

lemma push_gen (e : S ⟶ T) (D : Face S d) :
    push R d e (gen R D) = gen R (forward e D) := build_gen _ _

def free (R : Type) [CommRing R] (t d : ℕ) : Diagram R t where
  obj S := ModuleCat.of R (FaceModule R S d)
  map e := ModuleCat.ofHom (push R d e)
  map_id S := by
    apply ModuleCat.hom_ext
    apply gen_ext
    intro D
    exact push_gen _ _
  map_comp e f := by
    apply ModuleCat.hom_ext
    apply gen_ext
    intro D
    change push R d (e ≫ f) (gen R D) = push R d f (push R d e (gen R D))
    rw [push_gen,push_gen,push_gen]
    rfl

end IsoComm.V19.Cech.Nerve

