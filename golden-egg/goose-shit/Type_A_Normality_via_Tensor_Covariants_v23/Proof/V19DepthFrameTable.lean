import Proof.V19DepthFrame

/-! # Finite generation and tangent bounds for normalized tables -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

variable {n m : ℕ} {S : Finset (Fin (count n m))} {a : ↥S}
variable {T : Type*} [CommRing T]

lemma Data.X_apply (D : Data m T) (h : D.Normalized (box a)) (i j : Fin m) :
    D.X i j = D.c ((box a j).1.val+1) (box a j).2.val i := by
  rw [← D.xcol,h j,mulVec_single_one]
  rfl

lemma Data.Y_apply (D : Data m T) (h : D.Normalized (box a)) (i j : Fin m) :
    D.Y i j = D.c (box a j).1.val ((box a j).2.val+1) i := by
  rw [← D.ycol,h j,mulVec_single_one]
  rfl

structure Table (a : ↥S) (T : Type*) [CommRing T] where
  D : Data m T
  x : Fin n → T
  y : Fin n → T
  u : ↥S → T
  norm : D.Normalized (box a)
  inv : ∀ j, (D.columns (box j)).det * u j = 1

namespace Table
variable [Algebra ℂ T] (E : Table a T)

def Generated : Prop :=
  ∀ C : Subalgebra ℂ T, (∀ i, E.x i ∈ C) → (∀ i, E.y i ∈ C) →
    (∀ p q i, E.D.c p q i ∈ C) → (∀ j, E.u j ∈ C) → C = ⊤

def gen (i : Fin n ⊕ Fin n ⊕ (Fin (m+1) × Fin (m+1) × Fin m) ⊕ ↥S) : T :=
  i.elim E.x (Sum.elim E.y (Sum.elim
    (fun t => E.D.c t.1.val t.2.1.val t.2.2) E.u))

lemma finite (h : E.Generated) : Algebra.FiniteType ℂ T := by
  let C := Algebra.adjoin ℂ (Set.range E.gen)
  have hg (i) : E.gen i ∈ C := Algebra.subset_adjoin (Set.mem_range_self i)
  refine ⟨⟨Finset.univ.image E.gen,?_⟩⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  refine h C (fun i => hg (.inl i)) (fun i => hg (.inr (.inl i))) ?_
    (fun j => hg (.inr (.inr (.inr j))))
  have hb (p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) (i : Fin m) : E.D.c p q i ∈ C :=
    hg (.inr (.inr (.inl (⟨p, Nat.lt_succ_of_le hp⟩, ⟨q, Nat.lt_succ_of_le hq⟩, i))))
  intro p q
  induction p with
  | zero =>
    induction q with
    | zero => exact hb _ _ (Nat.zero_le _) (Nat.zero_le _)
    | succ q ih =>
      intro i
      rw [← E.D.ycol,mulVec,dotProduct]
      refine C.sum_mem fun j _ => C.mul_mem ?_ (ih j)
      rw [E.D.Y_apply E.norm]
      exact hb _ _ (box a j).1.isLt.le (box a j).2.isLt _
  | succ p ih =>
    intro i
    rw [← E.D.xcol,mulVec,dotProduct]
    refine C.sum_mem fun j _ => C.mul_mem ?_ (ih j)
    rw [E.D.X_apply E.norm]
    exact hb _ _ (box a j).1.isLt (box a j).2.isLt.le _

variable {L : Type*} [Field L] [Algebra ℂ L] [Algebra T L]

private def constants (D : Derivation ℂ T L) : Subalgebra ℂ T where
  carrier := {x | D x = 0}
  add_mem' hx hy := (map_add D _ _).trans (by rw [show D _ = 0 from hx,show D _ = 0 from hy,add_zero])
  mul_mem' hx hy := (D.leibniz _ _).trans (by rw [show D _ = 0 from hx,show D _ = 0 from hy,
    smul_zero,smul_zero,add_zero])
  algebraMap_mem' r := D.map_algebraMap r
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero

lemma rigid (hg : E.Generated) (D : Derivation ℂ T L) (hx : ∀ i, D (E.x i) = 0)
    (hy : ∀ i, D (E.y i) = 0) (hc : ∀ p q i, D (E.D.c p q i) = 0) : D = 0 := by
  have h : constants D = ⊤ := by
    refine hg _ hx hy hc ?_
    intro j
    have hr : D ((E.D.columns (box j)).det) = 0 := by
      change (E.D.columns (box j)).det ∈ constants D
      exact det_mem _ _ fun _ _ => hc _ _ _
    have e : (E.D.columns (box j)).det * E.u j = 1 := E.inv j
    have h' := congrArg D e
    rw [D.leibniz,hr,smul_zero,add_zero,Derivation.map_one_eq_zero] at h'
    have he : E.u j • ((E.D.columns (box j)).det • D (E.u j)) = 0 := by rw [h',smul_zero]
    rw [← mul_smul,mul_comm,e,one_smul] at he
    exact he
  ext x
  change x ∈ constants D
  rw [h]
  exact Algebra.mem_top

theorem upper (hg : E.Generated) (F : Type*) [Field F] [Algebra ℂ F] [Algebra T F] :
    Module.Finite F (Derivation ℂ T F) ∧
      Module.finrank F (Derivation ℂ T F) ≤ 2*(m+n) :=
  Smooth.bound E.D.xcol E.D.ycol E.D.comm (fun j => ⟨_,_,E.norm j⟩) E.x E.y (E.rigid hg)

end Table
end IsoComm.V19.Hilb.Frame

