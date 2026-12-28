import Proof.V19CxNerveBoundary

/-!
# Contraction of the augmented simplex at an arbitrary vertex
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


variable {S : Open t}

def simple (R : Type) [CommRing R] (S : Open t) (d : ℕ)
    (D : Finset (Fin t)) : FaceModule R S d :=
  if h : D.card = d ∧ D ⊆ S.val then gen R (S:=S) (d:=d) ⟨⟨D,h.1⟩,h.2⟩ else 0

lemma simple_gen (D : Face S d) :
    simple R S d D.val.val = gen R D := dite_eq_left ⟨D.val.property,D.property⟩

def cone (R : Type) [CommRing R] (S : Open t) (d : ℕ) (j : Fin t) :
    FaceModule R S d →ₗ[R] FaceModule R S (d+1) :=
  build fun D => if j ∈ D.val.val then 0 else
    sign R D.val.val j • simple R S (d+1) (insert j D.val.val)

lemma cone_gen (D : Face S d) (j : Fin t) :
    cone R S d j (gen R D) = if j ∈ D.val.val then 0 else
      sign R D.val.val j • simple R S (d+1) (insert j D.val.val) :=
  build_gen _ _

lemma cone_simple {D : Finset (Fin t)} (hd : D.card = d) (h : D ⊆ S.val) (j : Fin t) :
    cone R S d j (simple R S d D) = if j ∈ D then 0 else
      sign R D j • simple R S (d+1) (insert j D) := by
  rw [simple,dite_eq_left ⟨hd,h⟩,cone_gen]

lemma bd_simple {D : Finset (Fin t)} (hd : D.card = d+1) (h : D ⊆ S.val) :
    bd R S d (simple R S (d+1) D) = ∑ i ∈ D, sign R D i • simple R S d (D.erase i) := by
  rw [simple,dite_eq_left ⟨hd,h⟩,bd_gen,← Finset.sum_attach D]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (sign R D i.val • ·) (simple_gen (R:=R) (cut (S:=S) ⟨⟨D,hd⟩,h⟩ i)).symm

lemma sign_self (R : Type) [CommRing R] (D : Finset (Fin t)) (j : Fin t) :
    sign R (insert j D) j = sign R D j := by
  simp [sign,Finset.filter_insert]

lemma mixed (R : Type) [CommRing R] {D : Finset (Fin t)} {i j : Fin t} (hi : i ∈ D)
    (hj : j ∉ D) :
    sign R D i * sign R (D.erase i) j + sign R D j * sign R (insert j D) i = 0 := by
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  rcases lt_or_gt_of_ne hne with k|k
  · have he : sign R (insert j D) i = sign R D i := by
      simpa only [Finset.erase_insert hj] using
        (sign_erase_gt R (E := insert j D) k).symm
    rw [he,sign_erase_lt R hi k,neg_mul,mul_comm,add_neg_cancel]
  · have he : sign R (insert j D) i = -sign R D i := by
      simpa only [Finset.erase_insert hj] using sign_erase_lt R (Finset.mem_insert_self j D) k
    rw [he,sign_erase_gt R k,mul_neg,mul_comm,add_neg_cancel]

end IsoComm.V19.Cech.Nerve

