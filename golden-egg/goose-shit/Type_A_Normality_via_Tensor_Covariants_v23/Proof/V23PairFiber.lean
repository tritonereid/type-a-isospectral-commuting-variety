import Proof.V23PairTranscendence
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
# Common residue field for two ordered geometric points
-/
noncomputable section
namespace IsoComm.V23.Pair
open Algebra
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 75000
set_option maxHeartbeats 600000
variable {k R L : Type} [Field k] [CommRing R] [Algebra k R] [Field L] [Algebra k L]

lemma residue_lift (p : Ideal R) [p.IsPrime] (f : R →ₐ[k] L) (h : p = RingHom.ker f.toRingHom) :
    ∃ g : p.ResidueField →ₐ[k] L, ∀ x, g (algebraMap R p.ResidueField x) = f x := by
  have he : p.primeCompl ≤ (IsUnit.submonoid L).comap f := by
    intro x hx
    change IsUnit (f x)
    exact isUnit_iff_ne_zero.mpr fun hz => hx (h.ge hz)
  exact ⟨Ideal.ResidueField.liftₐ p f h.le he,Ideal.ResidueField.liftₐ_algebraMap p f h.le he⟩

theorem in_fiber (p : Ideal R) [p.IsPrime] [Algebra p.ResidueField L]
    {U : Type} [CommRing U] [Algebra R U] (g : U →+* L)
    (h : ∀ x, g (algebraMap R U x) =
      algebraMap p.ResidueField L (algebraMap R p.ResidueField x)) :
    ∃ F : p.Fiber U →ₐ[p.ResidueField] L, ∀ x : U, g x ∈ F.range := by
  let := ((algebraMap p.ResidueField L).comp (algebraMap R p.ResidueField)).toAlgebra
  have : IsScalarTower R p.ResidueField L := .of_algebraMap_eq fun x => rfl
  let a : U →ₐ[R] L := { __ := g, commutes' := h }
  let F : p.Fiber U →ₐ[p.ResidueField] L :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) a fun _ _ => .all _ _
  refine ⟨F,fun x => ⟨1 ⊗ₜ[R] x,?_⟩⟩
  change F (1 ⊗ₜ[R] x) = g x
  unfold F
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

end IsoComm.V23.Pair
