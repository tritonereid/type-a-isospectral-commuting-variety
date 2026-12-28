import Proof.V19DepthFrameExpress
import Proof.V19DepthFrameCramer

/-! # Polynomial density detects the graph projection at every closed point -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Table
open Words IsoComm.Density
variable {n m : ℕ} {S : Finset (Fin (count n m))} {a : ↥S}
variable {T : Type*} [CommRing T] [Algebra ℂ T]

def fractions (C : Subalgebra ℂ T) (b : T →ₐ[ℂ] ℂ) : Subalgebra ℂ T where
  carrier := {u | ∃ w ∈ C, b w ≠ 0 ∧ w*u ∈ C}
  zero_mem' := ⟨1,C.one_mem,by simp,by simp⟩
  one_mem' := ⟨1,C.one_mem,by simp,by simp⟩
  algebraMap_mem' z := ⟨1,C.one_mem,by simp,by rw [one_mul]; exact C.algebraMap_mem _⟩
  add_mem' := by
    rintro u v ⟨w,hw,ew,wu⟩ ⟨z,hz,ez,zv⟩
    refine ⟨w*z,C.mul_mem hw hz,by rw [map_mul]; exact mul_ne_zero ew ez,?_⟩
    rw [show w*z*(u+v) = z*(w*u)+w*(z*v) by ring]
    exact C.add_mem (C.mul_mem hz wu) (C.mul_mem hw zv)
  mul_mem' := by
    rintro u v ⟨w,hw,ew,wu⟩ ⟨z,hz,ez,zv⟩
    refine ⟨w*z,C.mul_mem hw hz,by rw [map_mul]; exact mul_ne_zero ew ez,?_⟩
    rw [show w*z*(u*v) = (w*u)*(z*v) by ring]
    exact C.mul_mem wu zv

lemma sub_fractions (C : Subalgebra ℂ T) (b : T →ₐ[ℂ] ℂ) : C ≤ fractions C b :=
  fun u hu => ⟨1,C.one_mem,by simp,by rw [one_mul]; exact hu⟩

variable (E : Table a T) {f : T →ₐ[ℂ] A S} (hf : E.Over f) (b : T →ₐ[ℂ] ℂ)

include hf in
lemma x_express (i : Fin n) : E.x i ∈ E.expressions f b := by
  refine ⟨0,zx m i,fun _ => b (E.x i),?_,?_,rfl,?_⟩
  · exact fun _ _ => ⟨Polynomial.C _,fun _ => Polynomial.eval_C⟩
  · rw [pow_zero,one_mul,hf.x]
    rfl
  · intro s
    rw [pow_zero,one_mul]
    exact (at_zx (b ∘ E.x) (b ∘ E.y) s i).symm

include hf in
lemma y_express (i : Fin n) : E.y i ∈ E.expressions f b := by
  refine ⟨0,zy m i,fun _ => b (E.y i),?_,?_,rfl,?_⟩
  · exact fun _ _ => ⟨Polynomial.C _,fun _ => Polynomial.eval_C⟩
  · rw [pow_zero,one_mul,hf.y]
    rfl
  · intro s
    rw [pow_zero,one_mul]
    exact (at_zy (b ∘ E.x) (b ∘ E.y) s i).symm

include hf in
lemma c_express (p q : ℕ) (i : Fin m) : E.D.c p q i ∈ E.expressions f b := by
  let r := Function.update (tags a) i (p,q)
  refine ⟨1,minorPoly n r,minor (E.v b) r,minor_curve _ _,?_,?_,?_⟩
  · rw [pow_one,hf.col]
    exact column_minor a p q i
  · exact minor_eq (E.point b) a (E.point_norm b) p q i
  · intro s
    rw [pow_one]
    exact minor_diag (b ∘ E.x) (b ∘ E.y) s (E.v b) r

include hf in
lemma fractions_top (hg : E.Generated) :
    fractions (E.expressions f b) b = ⊤ := by
  let C := E.expressions f b
  refine hg _ (fun i => sub_fractions C b (E.x_express hf b i))
    (fun i => sub_fractions C b (E.y_express hf b i))
    (fun p q i => sub_fractions C b (E.c_express hf b p q i)) ?_
  intro j
  have hm : (E.D.columns (box j)).det ∈ C :=
    det_mem _ _ (fun _ _ => E.c_express hf b _ _ _)
  have hu : IsUnit (E.D.columns (box j)).det := isUnit_iff_exists_inv.mpr ⟨_,E.inv j⟩
  exact ⟨_,hm,(hu.map b).ne_zero,by rw [E.inv]; exact C.one_mem⟩

lemma closed_point_expr {u : T} (hu : u ∈ E.expressions f b)
    (hz : f u = 0) : b u = 0 := by
  obtain ⟨d,P,G,hG,hP,h₁,h₂⟩ := hu
  have he : (f u).val = 0 := congrArg Subtype.val hz
  rw [he,mul_zero,eq_comm,embed_zero] at hP
  have hd (s : Param m) : G (IsoComm.x s,IsoComm.y s) = 0 := by
    rw [h₂,hP,map_zero,mul_zero]
  rw [← h₁]
  exact vanishes_on_commuting hG hd (show Commute (E.point b).X (E.point b).Y
    from (E.point b).comm)

include hf in
theorem closed_points (hg : E.Generated) (u : T) (hu : f u = 0) : b u = 0 := by
  have h : u ∈ fractions (E.expressions f b) b := by
    rw [E.fractions_top hf b hg]
    exact Algebra.mem_top
  obtain ⟨w,_,hw,hwu⟩ := h
  have hz := E.closed_point_expr b hwu (by rw [map_mul,hu,mul_zero])
  rw [map_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hw

end Table
end IsoComm.V19.Hilb.Frame

