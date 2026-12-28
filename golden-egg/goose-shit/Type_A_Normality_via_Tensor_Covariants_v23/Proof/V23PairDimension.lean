import Proof.V23PairOrbit
import Proof.V23PairBounds
import Proof.V23PairFiber
import Proof.V19DepthDimBase
import Proof.V19CovFiber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Dimension and grade of the Hilbert–Chow fiber product -/
noncomputable section
namespace IsoComm.V23.Pair
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx Algebra
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1050000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

lemma component_bound (hS : S.Nonempty) (hT : T.Nonempty)
    (p : Ideal (Product S T)) [p.IsPrime] (hp : cycles S T ≤ p)
    (L : Type) [Field L] [IsAlgClosed L] [Algebra ℂ L]
    (h : (Product S T ⧸ p) →ₐ[ℂ] L) (hi : Function.Injective h) :
    ringKrullDim (Product S T ⧸ p) ≤ (↑(2*(m+n)) : WithBot ℕ∞) := by
  let e := h.comp (Ideal.Quotient.mkₐ ℂ p)
  have he : cycles S T ≤ RingHom.ker e.toRingHom := by
    intro x hx
    change h (Ideal.Quotient.mk p x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hp hx),map_zero]
  obtain ⟨f,g,q,hf,hg,eqf,eqg⟩ := lift_pair hS hT e he
  let P := RingHom.ker q.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨a,ha⟩ := residue_lift P q rfl
  let : Algebra P.ResidueField L := a.toRingHom.toAlgebra
  have : IsScalarTower ℂ P.ResidueField L := .of_algebraMap_eq fun x => (a.commutes x).symm
  obtain ⟨F,hF⟩ := in_fiber P f fun r => (eqf r).trans (ha r).symm
  obtain ⟨G,hG⟩ := in_fiber P g fun r => (eqg r).trans (ha r).symm
  have hh : ∀ x, h x ∈ F.range ⊔ G.range := by
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    change e x ∈ F.range ⊔ G.range
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y =>
      have ht : x ⊗ₜ[ℂ] y = left S T x * right S T y := by
        change _ = (x ⊗ₜ[ℂ] (1 : A T)) * ((1 : A S) ⊗ₜ[ℂ] y)
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [ht,map_mul,← hf,← hg]
      have hl : F.range ≤ F.range ⊔ G.range := le_sup_left
      have hr : G.range ≤ F.range ⊔ G.range := le_sup_right
      exact (F.range ⊔ G.range).mul_mem (hl (hF _)) (hr (hG _))
  have := finite hS hT
  have : FiniteType (R n m) (U S) := Fiber.chart_finite S
  have : FiniteType (R n m) (U T) := Fiber.chart_finite T
  refine (dimension_bound ℂ (R n m ⧸ P) P.ResidueField (D := Product S T ⧸ p) (L := L) h hi F G hh
    (PrimeStratum P).pfiber (fiber_dim_all P S) (fiber_dim_all P T)).trans ?_
  refine le_trans ?_ (Dimension.dim_base P)
  exact add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_add_right _ _))

lemma embed_field (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (Z : Prop) (h : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L]
    (f : A →ₐ[k] L), Function.Injective f → Z) : Z := by
  let F := FractionRing A
  let L := AlgebraicClosure F
  let φ : A →+* L := (algebraMap F L).comp (algebraMap A F)
  let : Algebra k L := (φ.comp (algebraMap k A)).toAlgebra
  let f : A →ₐ[k] L := {__ := φ, commutes' := fun _ => rfl}
  exact h L f ((algebraMap F L).injective.comp (IsFractionRing.injective A F))

theorem cycles_dimension (hS : S.Nonempty) (hT : T.Nonempty)
    (p : Ideal (Product S T)) [p.IsPrime] (hp : cycles S T ≤ p) :
    ringKrullDim (Product S T ⧸ p) ≤ (↑(2*(m+n)) : WithBot ℕ∞) := by
  exact embed_field ℂ (Product S T ⧸ p) _ (component_bound hS hT p hp)

theorem cycles_grade (hS : S.Nonempty) (hT : T.Nonempty) :
    (↑(Fintype.card (CoordIndex n m)) : ℕ∞) ≤
      (cycles S T).depth (ModuleCat.of (Product S T) (Product S T)) := by
  have h : Fintype.card (CoordIndex n m) = 2*(m+n) := by
    simp only [CoordIndex,Fintype.card_sum,Fintype.card_fin]
    omega
  rw [h]
  exact grade_of_dimension hS hT (cycles S T) (cycles_dimension hS hT)

end IsoComm.V23.Pair
