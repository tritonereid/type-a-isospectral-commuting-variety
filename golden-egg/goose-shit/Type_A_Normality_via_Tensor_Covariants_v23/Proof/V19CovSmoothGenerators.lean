import Proof.V19CovSmoothOrbit

/-!
# Finite generation and the tangent bound
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Matrix Interpolation
open scoped Classical
variable {n m : ℕ} {S : Finset (Fin (count n m))} (a : ↥S)

theorem all_mem (T : Subalgebra ℂ (A S)) (hx : ∀ i, sx S i ∈ T)
    (hy : ∀ i, sy S i ∈ T) (hc : ∀ p q i, col a p q i ∈ T)
    (hr : ∀ j : ↥S, rat j (box a) ∈ T) : T = ⊤ := by
  have hrat (j : ↥S) (b : Box m) : rat j b ∈ T := by
    rw [← rat_mul j a b, rat_det a b]
    exact T.mul_mem (hr j) (det_mem T _ fun _ _ => hc _ _ _)
  let f := IsScalarTower.toAlgHom ℂ (A S) (K n m)
  have hf (x : A S) : x.val ∈ T.map f ↔ x ∈ T := by
    refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
    rintro ⟨y,hy,e⟩
    exact (show y = x from Subtype.ext e) ▸ hy
  apply top_unique
  intro x _
  apply (hf x).mp
  exact orbit_generated a _ (fun i => (hf _).mpr (hx i)) (fun i => (hf _).mpr (hy i))
    (fun u v => (hf _).mpr (det_mem T _ fun _ _ => hc _ _ _))
    (fun j b => (hf _).mpr (hrat j b)) x

def gen (i : Fin n ⊕ Fin n ⊕ (Fin (m+1) × Fin (m+1) × Fin m) ⊕ ↥S) : A S :=
  i.elim (sx S) (Sum.elim (sy S) (Sum.elim
    (fun t => col a t.1.val t.2.1.val t.2.2) (fun j => rat j (box a))))

include a in
lemma finite_type : Algebra.FiniteType ℂ (A S) := by
  let T := Algebra.adjoin ℂ (Set.range (gen a))
  have hg (i) : gen a i ∈ T := Algebra.subset_adjoin (Set.mem_range_self i)
  refine ⟨⟨Finset.univ.image (gen a),?_⟩⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  refine all_mem a T (fun i => hg (.inl i)) (fun i => hg (.inr (.inl i))) ?_
    (fun j => hg (.inr (.inr (.inr j))))
  have hb (p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) (i : Fin m) : col a p q i ∈ T :=
    hg (.inr (.inr (.inl (⟨p, Nat.lt_succ_of_le hp⟩, ⟨q, Nat.lt_succ_of_le hq⟩, i))))
  have hs (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) (r t : ℕ) (h : ∀ i, col a r t i ∈ T) (i : Fin m) :
      col a (p+r) (q+t) i ∈ T := by
    rw [← mult_col,mulVec,dotProduct]
    refine T.sum_mem fun j _ => T.mul_mem ?_ (h j)
    exact hb (p + (box a j).1.val) (q + (box a j).2.val)
      (by have := (box a j).1.isLt;omega) (by have := (box a j).2.isLt;omega) _
  intro p q
  induction p with
  | zero =>
    induction q with
    | zero => exact hb 0 0 (Nat.zero_le _) (Nat.zero_le _)
    | succ q ih => simpa only [Nat.one_add] using hs 0 1 (by decide) le_rfl 0 q ih
  | succ p ih => simpa only [Nat.one_add,Nat.zero_add] using hs 1 0 le_rfl (by decide) p q ih

variable {L : Type*} [Field L] [Algebra ℂ L] [Algebra (A S) L]

def constants (D : Derivation ℂ (A S) L) : Subalgebra ℂ (A S) where
  carrier := {x | D x = 0}
  add_mem' hx hy := (map_add D _ _).trans (by rw [show D _ = 0 from hx,show D _ = 0 from hy,add_zero])
  mul_mem' hx hy := (D.leibniz _ _).trans (by rw [show D _ = 0 from hx,show D _ = 0 from hy,
    smul_zero,smul_zero,add_zero])
  algebraMap_mem' r := D.map_algebraMap r
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero

lemma rigid (D : Derivation ℂ (A S) L) (hx : ∀ i, D (sx S i) = 0)
    (hy : ∀ i, D (sy S i) = 0) (hc : ∀ p q i, D (col a p q i) = 0) : D = 0 := by
  have h : constants D = ⊤ := by
    refine all_mem a _ hx hy hc ?_
    intro j
    have hr : D (rat a (box j)) = 0 := by
      change rat a (box j) ∈ constants D
      rw [rat_det]
      exact det_mem _ _ fun _ _ => hc _ _ _
    have e : rat a (box j) * rat j (box a) = 1 := by rw [rat_mul,rat_self]
    have h' := congrArg D e
    rw [D.leibniz,hr,smul_zero,add_zero,Derivation.map_one_eq_zero] at h'
    have he : rat j (box a) • (rat a (box j) • D (rat j (box a))) = 0 := by rw [h',smul_zero]
    rw [← mul_smul,mul_comm,e,one_smul] at he
    exact he
  ext x
  change x ∈ constants D
  rw [h]
  exact Algebra.mem_top

include a in
theorem chart_bound (L : Type*) [Field L] [Algebra ℂ L] [Algebra (A S) L] :
    Module.Finite L (Derivation ℂ (A S) L) ∧
      Module.finrank L (Derivation ℂ (A S) L) ≤ 2*(m+n) := by
  exact bound (X := mult a 1 0) (Y := mult a 0 1) (c := col a)
    (fun p q => by rw [mult_col,Nat.one_add,Nat.zero_add])
    (fun p q => by rw [mult_col,Nat.one_add,Nat.zero_add]) (mult_comm a)
    (fun j => ⟨_,_,col_box a j⟩) (sx S) (sy S) (rigid a)

end IsoComm.V19.Hilb.Smooth
