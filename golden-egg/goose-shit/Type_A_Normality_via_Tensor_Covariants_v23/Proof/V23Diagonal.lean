import Proof.V19DepthOpen
import Mathlib.RingTheory.Smooth.Basic

/-! # Coordinate projection onto one plane per part, Remark 4.2 -/

noncomputable section
namespace IsoComm.V23.Parts
open V19 V19.Stratum V19.Cx Coloring MvPolynomial
variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)

abbrev Part := ↥s.points
abbrev PlaneRing := MvPolynomial (Part s ⊕ Part s) ℂ

def block (a : Label n m) : Part s := ⟨s.label a, by
  cases a with
  | inl i => exact Finset.mem_union_left _ ((s.mem_zs _).mpr ⟨i,rfl⟩)
  | inr k => exact Finset.mem_union_right _ ((s.mem_ps _).mpr ⟨k,rfl⟩)⟩

lemma block_onto : Function.Surjective (block s) := by
  intro t
  rcases Finset.mem_union.mp t.prop with hz|hp
  · obtain ⟨i,hi⟩ := (s.mem_zs _).mp hz
    exact ⟨.inl i,Subtype.ext hi⟩
  · obtain ⟨k,hk⟩ := (s.mem_ps _).mp hp
    exact ⟨.inr k,Subtype.ext hk⟩

def coords : CoordIndex n m → Part s ⊕ Part s
  | .inl (.inl i) => .inl (block s (.inl i))
  | .inl (.inr i) => .inr (block s (.inl i))
  | .inr (.inl k) => .inl (block s (.inr k))
  | .inr (.inr k) => .inr (block s (.inr k))

@[simp] lemma coords_x (a : Label n m) : coords s (varX a) = .inl (block s a) := by
  cases a <;> rfl

@[simp] lemma coords_y (a : Label n m) : coords s (varY a) = .inr (block s a) := by
  cases a <;> rfl

lemma coords_onto : Function.Surjective (coords s) := by
  rintro (i|i) <;> obtain ⟨a,rfl⟩ := block_onto s i
  · exact ⟨varX a,coords_x s a⟩
  · exact ⟨varY a,coords_y s a⟩

lemma coords_eq (i j : CoordIndex n m) :
    coords s i = coords s j ↔ s.colour i = s.colour j := by
  obtain ⟨a,ha|ha⟩ := all_coords i <;> obtain ⟨b,hb|hb⟩ := all_coords j <;>
    rw [← ha,← hb] <;> simp [block]

def select : TestPoly n m →ₐ[ℂ] PlaneRing s := rename (coords s)

theorem ker_select : s.diagonal = RingHom.ker (select s).toRingHom := by
  apply le_antisymm
  · refine Diagonal.ideal_le.mpr fun i j h => ?_
    change rename (coords s) (X i - X j : TestPoly n m) = 0
    rw [map_sub,rename_X,rename_X,(coords_eq s i j).mpr h,sub_self]
  · let g := Function.surjInv (coords_onto s)
    have ha : (Diagonal.anchor s.colour ∘ g) ∘ coords s =
        Diagonal.chooseLabel s.colour (Diagonal.dependent s.colour) := by
      funext i
      rw [Diagonal.all_labels,Function.comp_apply,Function.comp_apply]
      exact Diagonal.anchor_eq ((coords_eq s _ _).mp (Function.surjInv_eq _ _))
    intro f hf
    change rename (coords s) f = 0 at hf
    apply (Diagonal.mem_kernel _ _).mpr
    rw [← ha,← rename_rename,hf,map_zero]

def projection : (TestPoly n m ⧸ s.diagonal) ≃ₐ[ℂ] PlaneRing s :=
  (Ideal.quotientEquivAlgOfEq ℂ (ker_select s)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := select s)
      (rename_surjective _ (coords_onto s)))

theorem projection_mk (f : TestPoly n m) :
    projection s (Ideal.Quotient.mk _ f) = rename (coords s) f := rfl

theorem smooth : Algebra.Smooth ℂ (TestPoly n m ⧸ s.diagonal) := by
  let : Algebra.Smooth ℂ (PlaneRing s) := {}
  exact Algebra.Smooth.of_equiv (projection s).symm

end IsoComm.V23.Parts
