import Proof.V19CxNerveCone

/-!
# Pointwise exactness of the augmented resolution
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


variable {S : Open t}

lemma contract_simple {D : Finset (Fin t)} (hd : D.card = d+1) (h : D ⊆ S.val)
    (j : Fin t) (hj : j ∈ S.val) :
    cone R S d j (bd R S d (simple R S (d+1) D)) +
      bd R S (d+1) (cone R S (d+1) j (simple R S (d+1) D)) = simple R S (d+1) D := by
  have hde (i : Fin t) (hi : i ∈ D) : (D.erase i).card = d := by
    rw [Finset.card_erase_of_mem hi,hd,Nat.add_sub_cancel]
  have hse (i : Fin t) : D.erase i ⊆ S.val := (Finset.erase_subset i D).trans h
  rw [bd_simple hd h,cone_simple hd h,map_sum]
  by_cases hD : j ∈ D
  · rw [ite_eq_left hD,map_zero,add_zero,Finset.sum_eq_single j]
    · have he : sign R (D.erase j) j = sign R D j := by
        simpa only [Finset.insert_erase hD] using (sign_self R (D.erase j) j).symm
      rw [map_smul,cone_simple (hde j hD) (hse j),ite_eq_right (Finset.notMem_erase _ _),
        he,Finset.insert_erase hD,smul_smul,sign_square,one_smul]
    · intro i hi hij
      rw [map_smul,cone_simple (hde i hi) (hse i),
        ite_eq_left (Finset.mem_erase.mpr ⟨Ne.symm hij,hD⟩),smul_zero]
    · exact fun h' => (h' hD).elim
  · have hd' : (insert j D).card = d+1+1 := by rw [Finset.card_insert_of_notMem hD,hd]
    have h' : insert j D ⊆ S.val := Finset.insert_subset hj h
    rw [ite_eq_right hD,map_smul,bd_simple hd' h',Finset.sum_insert hD,smul_add,sign_self,
      Finset.erase_insert hD,smul_smul,sign_square,one_smul,Finset.smul_sum,
      add_left_comm,← Finset.sum_add_distrib]
    suffices he : ∀ i ∈ D,
        cone R S d j (sign R D i • simple R S d (D.erase i)) +
          sign R D j • sign R (insert j D) i •
            simple R S (d+1) ((insert j D).erase i) = 0 by
      rw [Finset.sum_eq_zero he,add_zero]
    intro i hi
    have hne : i ≠ j := fun e => hD (e ▸ hi)
    rw [map_smul,cone_simple (hde i hi) (hse i),
      ite_eq_right (fun h' => hD (Finset.mem_erase.mp h').2),Finset.erase_insert_of_ne (Ne.symm hne),
      smul_smul,smul_smul,← add_smul,mixed R hi hD,zero_smul]

theorem contract (x : FaceModule R S (d+1)) (j : Fin t) (hj : j ∈ S.val) :
    cone R S d j (bd R S d x) + bd R S (d+1) (cone R S (d+1) j x) = x := by
  suffices h : (cone R S d j).comp (bd R S d) + (bd R S (d+1)).comp
        (cone R S (d+1) j) = LinearMap.id by exact DFunLike.congr_fun h x
  apply gen_ext
  intro D
  have h := contract_simple (R:=R) D.val.property D.property j hj
  rw [simple_gen] at h
  exact h

end IsoComm.V19.Cech.Nerve

