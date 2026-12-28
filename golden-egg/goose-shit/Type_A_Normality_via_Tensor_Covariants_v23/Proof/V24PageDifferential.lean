import Proof.V24PageCouple

/-! # The first page and the differential computed by lifting the connecting map -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

lemma memZ_one (p a : ℤ) (x : C.E p a) : x ∈ C.Z 1 p a :=
  ⟨_, C.i_id _ _ _⟩

lemma memB_one (p a : ℤ) (x : C.E p a) : x ∈ C.B 1 p a ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ (C.B 1 p a).zero_mem⟩
  obtain ⟨y,hy,rfl⟩ := C.memB.mp h
  rw [add_sub_cancel_right,C.i_id] at hy
  rw [hy, map_zero]

def first (p a : ℤ) : C.P 1 p a ≃ₗ[R] C.E p a :=
  quotientEquiv (C.π 1 p a) (C.Z 1 p a).subtype (C.π_surj _ _ _)
    (fun x => ⟨⟨x,C.memZ_one p a x⟩,rfl⟩)
    (fun x => (C.π_eq_zero x).trans (C.memB_one _ _ _))

lemma first_apply (p a : ℤ) (x : C.Z 1 p a) : C.first p a (C.π 1 p a x) = x.val :=
  quotientEquiv_apply _ _ _ _ _ _

section Lift

variable {r p a q b : ℤ} (hp : p+r = q) (ha : a+1 = b)

include hp ha in
lemma exists_lift (x : C.Z r p a) :
    ∃ y, C.i (p+1) q b y = C.k p a b x.val := by
  subst q b
  exact C.memZ.mp x.property

include hp in
lemma proj_eq_of_lift {y z : C.D q b}
    (h : C.i (p+1) q b y = C.i (p+1) q b z) : C.proj r q b y = C.proj r q b z := by
  apply sub_eq_zero.mp
  rw [← map_sub,C.proj_eq_zero]
  exact C.memB.mpr ⟨y-z,by rw [show q+1-r = p+1 by omega, map_sub, h, sub_self],rfl⟩

def preD : C.Z r p a →ₗ[R] C.P r q b where
  toFun x := C.proj r q b (C.exists_lift hp ha x).choose
  map_add' x y := by
    rw [← map_add]
    apply C.proj_eq_of_lift hp
    rw [(C.exists_lift hp ha _).choose_spec,map_add,(C.exists_lift hp ha x).choose_spec,
      (C.exists_lift hp ha y).choose_spec, Submodule.coe_add, map_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    apply C.proj_eq_of_lift hp
    rw [(C.exists_lift hp ha _).choose_spec,map_smul,(C.exists_lift hp ha x).choose_spec,
      Submodule.coe_smul_of_tower, map_smul]

lemma preD_zero (x : C.Z r p a) (h : C.π r p a x = 0) : C.preD hp ha x = 0 := by
  obtain ⟨y,_,hy⟩ := C.memB.mp ((C.π_eq_zero x).mp h)
  apply (C.proj_eq_zero _).mpr
  refine C.memB.mpr ⟨(C.exists_lift hp ha x).choose,?_,rfl⟩
  rw [show q+1-r = p+1 by omega, (C.exists_lift hp ha x).choose_spec, ← hy,
    (C.jk p a b ha).apply_apply_eq_zero]

/-- The differential from `(p,a-p)` to `(p+r,a-p+1-r)` on page `r`. -/
def d : C.P r p a →ₗ[R] C.P r q b :=
  descend (C.π r p a) (C.preD hp ha) (C.π_surj _ _ _) (C.preD_zero hp ha)

lemma d_apply (x : C.Z r p a) {y : C.D q b}
    (h : C.i (p+1) q b y = C.k p a b x.val) :
    C.d hp ha (C.π r p a x) = C.proj r q b y := by
  rw [d,descend_apply]
  exact C.proj_eq_of_lift hp ((C.exists_lift hp ha x).choose_spec.trans h.symm)

lemma d_proj (x : C.D p a) : C.d hp ha (C.proj r p a x) = 0 := by
  exact (C.d_apply hp ha ⟨_, C.j_memZ r p a x⟩
    ((map_zero _).trans ((C.jk p a b ha).apply_apply_eq_zero x).symm)).trans (map_zero _)

lemma d_comp_d {t c : ℤ} (hq : q+r = t) (hb : b+1 = c) (x : C.P r p a) :
    C.d hq hb (C.d hp ha x) = 0 := by
  obtain ⟨z,rfl⟩ := C.π_surj _ _ _ x
  obtain ⟨y,hy⟩ := C.exists_lift hp ha z
  rw [C.d_apply hp ha z hy, C.d_proj]

end Lift

end Couple
end IsoComm.V23.Page
