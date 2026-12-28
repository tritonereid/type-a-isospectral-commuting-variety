import Proof.V19CxFramePlane

/-!
# Plane ideals and their monomial coordinate charts
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


lemma Data.normal_mul_zero (D : Data m T) {p : Plane T} (h : D.normal p = 0)
    (q : Plane T) : D.normal (q * p) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.smul_eq_C_mul,map_smul,h,smul_zero]
  | add x y hx hy => rw [add_mul,map_add,hx,hy,add_zero]
  | mul_X r i hr =>
    rw [mul_comm r,mul_assoc]
    fin_cases i
    · exact (D.normal_x (r * p)).trans (by rw [hr,mulVec_zero])
    · exact (D.normal_y (r * p)).trans (by rw [hr,mulVec_zero])

def Data.ideal (D : Data m T) : Ideal (Plane T) where
  carrier := {x | D.normal x = 0}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := by
    change D.normal (x+y) = 0
    rw [map_add,hx,hy,add_zero]
  smul_mem' r _ h := D.normal_mul_zero h r

lemma Data.mem_ideal (D : Data m T) {p : Plane T} : p ∈ D.ideal ↔ D.normal p = 0 := Iff.rfl

def combine (b : Box m) : (Fin m → T) →ₗ[T] Plane T where
  toFun w := ∑ j, w j • mon (b j).1.val (b j).2.val
  map_add' w v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r w := by simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,RingHom.id_apply,smul_eq_mul]

lemma combine_single (b : Box m) (j : Fin m) :
    combine (T:=T) b (Pi.single j 1) = mon (b j).1.val (b j).2.val := by
  change ∑ i, (Pi.single j 1 : Fin m → T) i • mon (b i).1.val (b i).2.val = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

lemma Data.normal_combine (D : Data m T) (b : Box m) (w : Fin m → T) :
    D.normal (combine b w) = D.columns b *ᵥ w := by
  change D.normal (∑ i, w i • mon (b i).1.val (b i).2.val) = _
  funext k
  simp only [map_sum,map_smul,D.normal_mon,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mulVec,dotProduct,Data.columns,of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma Data.normalized_columns (D : Data m T) {b : Box m} (h : D.Normalized b) : D.columns b = 1 := by
  ext i j : 1
  by_cases e : i = j <;> simp [Data.columns,h j,e,Matrix.one_apply]

lemma Data.normalized_combine (D : Data m T) {b : Box m} (h : D.Normalized b) (w : Fin m → T) :
    D.normal (combine b w) = w := by
  rw [D.normal_combine,D.normalized_columns h,one_mulVec]

def BasisAt (I : Ideal (Plane T)) (b : Box m) : Prop :=
  ∀ f : Plane T, ∃! w : Fin m → T, f - combine b w ∈ I

def Chart (S : Finset (Fin (count n m))) (T : Type*) [CommRing T] :=
  {I : Ideal (Plane T) // ∀ i : ↥S, BasisAt I (box i)}

lemma Data.basis (D : Data m T) {b : Box m} (h : IsUnit (D.columns b).det) :
    BasisAt D.ideal b := by
  intro f
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr h
  obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (D.normal f)
  simp only [D.mem_ideal,map_sub,D.normal_combine,sub_eq_zero]
  exact ⟨w,hw.symm,fun v hv => Matrix.mulVec_injective_of_isUnit hu (hv.symm.trans hw.symm)⟩

def Data.chart (D : Data m T) (a : ↥S) (h : D.Plus a) : Chart S T :=
  ⟨D.ideal,fun i => D.basis (h.2 i)⟩

end IsoComm.V19.Hilb.Frame

