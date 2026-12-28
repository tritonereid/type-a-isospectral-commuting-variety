import Proof.V19CxFrameChart

/-!
# Compatibility of the universal plane ideal with arbitrary scalar extension
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


variable {b : Box m}

def Data.rel (D : Data m T) (b : Box m) (p q : ℕ) : Plane T :=
  mon p q - combine b (D.c p q)

lemma Data.rel_mem (D : Data m T) (h : D.Normalized b) (p q : ℕ) :
    D.rel b p q ∈ D.ideal := by
  rw [D.mem_ideal,Data.rel,map_sub,D.normal_mon,D.normalized_combine h,sub_self]

theorem Data.ideal_le (D : Data m T) (h : D.Normalized b) (K : Ideal (Plane T)) :
    D.ideal ≤ K ↔ ∀ p q, D.rel b p q ∈ K := by
  refine ⟨fun H p q => H (D.rel_mem h p q),fun H x hx => ?_⟩
  have e (f : Plane T) : f - combine b (D.normal f) ∈ K := by
    induction f using plane_induction with
    | h p q => rw [D.normal_mon]; exact H _ _
    | a x y hx hy => rw [map_add,map_add,add_sub_add_comm]; exact K.add_mem hx hy
    | s r x hx =>
      rw [map_smul,map_smul,← smul_sub,MvPolynomial.smul_eq_C_mul]
      exact K.mul_mem_left _ hx
  simpa only [D.mem_ideal.mp hx,map_zero,sub_zero] using e x

lemma map_mon (f : T →+* B) (p q : ℕ) :
    MvPolynomial.map f (mon p q) = mon p q := by simp [mon]

lemma map_combine (f : T →+* B) (b : Box m) (w : Fin m → T) :
    MvPolynomial.map f (combine b w) = combine b (f ∘ w) := by
  change MvPolynomial.map f (∑ j, w j • mon (b j).1.val (b j).2.val) =
    ∑ j, f (w j) • mon (b j).1.val (b j).2.val
  simp only [map_sum,MvPolynomial.smul_eq_C_mul,map_mul,map_mon,map_C]

lemma Data.map_rel (D : Data m T) (f : T →+* B) (b : Box m) (p q : ℕ) :
    MvPolynomial.map f (D.rel b p q) = (D.map f).rel b p q := by
  rw [Data.rel,map_sub,map_mon,map_combine]
  rfl

lemma Data.map_normalized (D : Data m T) (f : T →+* B) (h : D.Normalized b) :
    (D.map f).Normalized b := by
  intro j
  funext i
  change f (D.c _ _ i) = _
  by_cases h' : i = j <;> simp [h j,h']

theorem Data.map_ideal (D : Data m T) (f : T →+* B) (h : D.Normalized b) :
    D.ideal.map (MvPolynomial.map f) = (D.map f).ideal := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap,D.ideal_le h]
    intro p q
    rw [Ideal.mem_comap,D.map_rel]
    exact (D.map f).rel_mem (D.map_normalized f h) p q
  · rw [(D.map f).ideal_le (D.map_normalized f h)]
    intro p q
    rw [← D.map_rel]
    exact Ideal.mem_map_of_mem _ (D.rel_mem h p q)

lemma Data.map_plus (D : Data m T) (f : T →+* B) (a : ↥S) (h : D.Plus a) :
    (D.map f).Plus a := by
  refine ⟨D.map_normalized f h.1,fun j => ?_⟩
  have h' := IsUnit.map f (h.2 j)
  rw [RingHom.map_det] at h'
  exact h'

def Chart.map (I : Chart S T) (a : ↥S) (f : T →+* B) : Chart S B :=
  ((I.table a).map f).chart a ((I.table a).map_plus f a (I.table_plus a))

theorem Chart.map_val (I : Chart S T) (a : ↥S) (f : T →+* B) :
    (I.map a f).val = I.val.map (MvPolynomial.map f) := by
  change ((I.table a).map f).ideal = _
  rw [← (I.table a).map_ideal f (I.table_plus a).1,I.table_ideal]

end IsoComm.V19.Hilb.Frame

