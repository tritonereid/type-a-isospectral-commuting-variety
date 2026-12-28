import Proof.V24PageDifferential

/-! # Cycles and boundaries on consecutive pages -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

variable {r p a q b : ℤ} (hr : 1 ≤ r) (hp : p+r = q) (ha : a+1 = b)

include hr in
lemma d_zero_iff (x : C.Z r p a) :
    C.d hp ha (C.π r p a x) = 0 ↔ x.val ∈ C.Z (r+1) p a := by
  subst q b
  constructor
  · obtain ⟨y,hy⟩ := C.memZ.mp x.property
    rw [C.d_apply rfl rfl x hy,C.proj_eq_zero,C.memB]
    rintro ⟨z,hz,hz'⟩
    rw [show p+r+1-r = p+1 by omega] at hz
    obtain ⟨t,ht⟩ := (C.ij _ _ (y-z)).mp (by rw [map_sub,hz',sub_self])
    rw [C.memZ,← add_assoc]
    refine ⟨t,?_⟩
    rw [← C.i_comp (p+1) (p+r) _ _ (by omega) (by omega), ht,map_sub,hy,hz,sub_zero]
  · intro h
    rw [C.memZ,← add_assoc] at h
    obtain ⟨t,ht⟩ := h
    have e := C.i_comp (p+1) (p+r) (p+r+1) (a+1) (by omega) (by omega) t
    rw [C.d_apply rfl rfl x (e.trans ht),C.proj_eq_zero]
    rw [(C.ij _ _).apply_apply_eq_zero]
    exact Submodule.zero_mem _

include hr in
lemma mem_range_d (x : C.Z r q b) :
    C.π r q b x ∈ (C.d hp ha).range ↔ x.val ∈ C.B (r+1) q b := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨z,rfl⟩ := C.π_surj _ _ _ u
    obtain ⟨y,hy⟩ := C.exists_lift hp ha z
    rw [C.d_apply hp ha z hy] at hu
    have hy' : C.j q b y ∈ C.B (r+1) q b := by
      refine C.memB.mpr ⟨y,?_,rfl⟩
      rw [show q+1-(r+1) = p by omega, ← C.i_comp p (p+1) q b (by omega) (by omega),
        hy, (C.ki p a b ha).apply_apply_eq_zero]
    have hz : x.val - C.j q b y ∈ C.B (r+1) q b :=
      C.B_mono hr (by omega) q b ((C.π_eq x ⟨_,C.j_memZ r q b y⟩).mp hu.symm)
    simpa only [sub_add_cancel] using (C.B (r+1) q b).add_mem hz hy'
  · intro h
    obtain ⟨y,hy,hx⟩ := C.memB.mp h
    rw [show q+1-(r+1) = p by omega, ← C.i_comp p (p+1) q b (by omega) (by omega)] at hy
    obtain ⟨z,hz⟩ := (C.ki p a b ha _).mp hy
    have hZ : z ∈ C.Z r p a := by
      subst q b
      exact C.memZ.mpr ⟨y,hz.symm⟩
    refine ⟨C.π r p a ⟨z,hZ⟩, (C.d_apply hp ha _ hz.symm).trans ?_⟩
    exact congrArg (C.π r q b) (Subtype.ext hx)

end Couple
end IsoComm.V23.Page
