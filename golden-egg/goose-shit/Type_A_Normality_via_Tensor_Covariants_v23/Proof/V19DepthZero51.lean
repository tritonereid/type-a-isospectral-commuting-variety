import Proof.V19DepthImageAction
import Proof.V19CxCompareZero

/-! # The two input actions on degree zero of the comparison -/

noncomputable section
namespace IsoComm.V19.Hilb.Compare
open Cx CategoryTheory CategoryTheory.Limits DerivedCategory Hyper Incidence
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

abbrev C (n m : ℕ) := (covCube n m).complex
abbrev T (n m : ℕ) := (twist m (Finset.univ : Finset (Fin n))).complex

abbrev Action (n m : ℕ) := R n m ⊕ Orderings m

def ca : Action n m → (C n m ⟶ C n m)
  | .inl p => (multiply p).map
  | .inr τ => (permute n τ).map

def ta : Action n m → (T n m ⟶ T n m)
  | .inl p => Cech.cochainMap (inputQ Finset.univ p)
  | .inr τ => Cech.cochainMap (inputS Finset.univ τ)

abbrev cAct (j : Action n m) := imageMap (ca j)
abbrev tAct (j : Action n m) := imageMap (ta j)

def moveQ (p : R n m) (F : Orderings m → unionIdeal n m)
    (σ : Orderings m) : unionIdeal n m :=
  ⟨qPoly σ p * (F σ).val, (unionIdeal n m).mul_mem_left _ (F σ).property⟩

def moveS (τ : Orderings m) (F : Orderings m → unionIdeal n m)
    (σ : Orderings m) : unionIdeal n m := F (σ*τ)

abbrev c0 (F : Orderings m → unionIdeal n m) : Ker (C n m) := covH0 n m F

abbrev zero (n m : ℕ) : Ker (C n m) ≃ₗ[R n m] Ker (T n m) :=
  comparison51H0 n m

def slot (E : Cell (count n m) 1) (v : (T n m).X 0) : Op n m :=
  (v E : (twist m (Finset.univ : Finset (Fin n))).part E.val).val

lemma slot_zero (F : Orderings m → unionIdeal n m)
    (E : Cell (count n m) 1) (σ : Orderings m) :
    slot E (zero n m (c0 F)).val σ = embed n m (F σ).val :=
  comparison51H0_apply F E σ

set_option backward.isDefEq.respectTransparency false in
lemma action_zero (j : Action n m) (x y : Ker (C n m)) (h : (ca j).f 0 x.val = y.val) :
    (ta j).f 0 (zero n m x).val = (zero n m y).val := by
  obtain ⟨F,rfl⟩ := (covH0 n m).surjective x
  rcases j with p|τ
  · have h' : c0 (moveQ p F) = y := Subtype.ext h
    subst y
    funext E
    apply Subtype.ext
    funext σ
    change pre (embed n m p) (slot E (zero n m (c0 F)).val) σ =
      slot E (zero n m (c0 (moveQ p F))).val σ
    simp only [pre_apply,slot_zero,moveQ,perm_embed,map_mul,mul_comm]
  · have h' : c0 (moveS τ F) = y := Subtype.ext h
    subst y
    funext E
    apply Subtype.ext
    funext σ
    change opS n τ (slot E (zero n m (c0 F)).val) σ =
      slot E (zero n m (c0 (moveS τ F))).val σ
    simp only [opS_apply,slot_zero,moveS]

def degreeZero (n m : ℕ) : H (C n m) 0 ≅ H (T n m) 0 :=
  atZero (K := C n m) (L := T n m) (zero n m)

lemma compatible (n m : ℕ) :
    Postnikov.Compatible cAct tAct (degreeZero n m).hom := by
  intro j
  exact atZero_compatible (zero n m) (ca j) (ta j) (action_zero j)

end IsoComm.V19.Hilb.Compare
