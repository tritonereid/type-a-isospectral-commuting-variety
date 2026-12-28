import Proof.V19CxBockBase

/-!
# The connecting map and descending a prime obstruction
-/

noncomputable section
namespace IsoComm.V19.Bock
open RingTheory.Sequence
open scoped Classical

variable {R : Type} [CommRing R]

namespace Diagram
variable (D : Diagram R) {L : List R} {z : R} {P : Ideal R} {a : ℕ}

lemma exact_step (h : D.Reg (L ++ [z])) (he : D.Exact L a) (he' : D.Exact L (a+1)) :
    D.Exact (L ++ [z]) a := by
  intro x hx
  obtain ⟨u,hu⟩ := (mem_red_append L z (D.d (a+1) x)).mp hx
  have hu' : D.Cycle L (a+1) u := by
    apply cancel_red (h (a+2))
    have ht := map_red (D.d (a+2)) hu
    rw [map_sub,D.dd,map_smul,zero_sub] at ht
    exact (red L _).neg_mem_iff.mp ht
  obtain ⟨v,hv⟩ := he' u hu'
  have hcy : D.Cycle L a (x - z • v) := by
    unfold Cycle
    rw [map_sub,map_smul,show D.d (a+1) x - z • D.d (a+1) v =
      D.d (a+1) x - z • u + z • (u - D.d (a+1) v) by rw [smul_sub]; abel]
    exact add_mem hu ((red L _).smul_mem z hv)
  obtain ⟨y,hy⟩ := he _ hcy
  refine ⟨y,(mem_red_append L z _).mpr ⟨v,?_⟩⟩
  rwa [sub_right_comm]

lemma obstruction_step (h : D.Reg (L ++ [z])) (he : D.Exact L a)
    (ho : D.Obstruction P L (a+1)) (hz : z ∈ P) :
    D.Obstruction P (L ++ [z]) a := by
  obtain ⟨x,_,hnb,hP⟩ := ho
  obtain ⟨u,hu⟩ := hP z hz
  refine ⟨u,(mem_red_append L z _).mpr ⟨x,?_⟩,?_,?_⟩
  · exact sub_mem_comm_iff.mp hu
  · rintro ⟨w,hw⟩
    obtain ⟨v,hv⟩ := (mem_red_append L z _).mp hw
    apply hnb
    refine ⟨v,cancel_red (h (a+1)) ?_⟩
    have ht := map_red (D.d (a+1)) hv
    rw [map_sub,map_sub,D.dd,map_smul,sub_zero] at ht
    rw [smul_sub,← sub_add_sub_cancel _ (D.d (a+1) u) _]
    exact add_mem hu ht
  · intro p hp
    obtain ⟨v,hv⟩ := hP p hp
    have hcy : D.Cycle L a (p • u - z • v) := by
      unfold Cycle
      have ht := sub_mem ((red L _).smul_mem z hv) ((red L _).smul_mem p hu)
      rw [smul_sub,smul_sub,smul_comm z p] at ht
      rw [map_sub,map_smul,map_smul]
      rwa [sub_sub_sub_cancel_left] at ht
    obtain ⟨w,hw⟩ := he _ hcy
    refine ⟨w,(mem_red_append L z _).mpr ⟨v,?_⟩⟩
    rwa [sub_right_comm]


lemma reg_left {K : List R} (h : D.Reg (L ++ K)) : D.Reg L := fun j =>
  ((isWeaklyRegular_append_iff _ _ _).mp (h j)).1

lemma exact_append (K : List R) (h : D.Reg (L ++ K)) (he : ∀ a, D.Exact L a) :
    ∀ j, D.Exact (L ++ K) j := by
  induction K generalizing L with
  | nil => simpa using he
  | cons z K ih =>
    rw [← List.singleton_append,← List.append_assoc] at h ⊢
    exact ih h fun j => D.exact_step (D.reg_left h) (he j) (he (j+1))

lemma descend (K : List R) (h : D.Reg (L ++ K)) (hK : ∀ z ∈ K, z ∈ P)
    (he : ∀ j < K.length, D.Exact L j) (ho : D.Obstruction P L K.length) :
    D.Obstruction P (L ++ K) 0 := by
  induction K generalizing L with
  | nil => simpa using ho
  | cons z K ih =>
    rw [← List.singleton_append,← List.append_assoc] at h ⊢
    rw [List.length_cons] at he ho
    have h' := D.reg_left h
    refine ih h (fun u hu => hK u (.tail _ hu)) (fun j hj => ?_)
      (D.obstruction_step h' (he _ (Nat.lt_succ_self K.length)) ho (hK _ (.head _)))
    exact D.exact_step h' (he _ (by omega)) (he _ (by omega))

lemma descend_nil (K : List R) (h : D.Reg K) (hK : ∀ z ∈ K, z ∈ P)
    (he : ∀ j < K.length, D.Exact [] j) (ho : D.Obstruction P [] K.length) :
    D.Obstruction P K 0 :=
  D.descend (L := []) K h hK he ho

end Diagram

end IsoComm.V19.Bock

