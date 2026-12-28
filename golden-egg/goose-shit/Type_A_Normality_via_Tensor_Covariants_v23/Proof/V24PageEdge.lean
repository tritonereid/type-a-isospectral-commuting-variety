import Proof.V24PageNaturality
import Proof.V24PageDiagonal

/-! # The critical edge map as a natural injection -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

variable {m p a r : ℤ}
  (h : C.Bounded m) (hp : 0 ≤ p) (hc : C.Concentrated p a)
  (hv : ∀ q, Subsingleton (C.E q (a-1)))

include h hp hc in
lemma proj_zero (hs : p < r) (x : C.D p a) :
    C.i 0 p a x = 0 ↔ C.proj r p a x = 0 := by
  rw [C.proj_graded_zero h hp hs,graded,LinearMap.comp_apply,C.gr_zero,C.column_top h hp hc]
  exact (Submodule.mem_bot R).symm

/-- The sole surviving associated graded piece accounts for all of total degree `a`. -/
def sole (hm : m < r) (hs : p < r) : C.D 0 a ≃ₗ[R] C.P r p a :=
  quotientEquiv (C.i 0 p a) (C.proj r p a) (C.column_surj h hp hc)
    (C.proj_surj h (by omega) a) (C.proj_zero h hp hc hs)

lemma sole_apply (hm : m < r) (hs : p < r) (x : C.D p a) :
    C.sole h hp hc hm hs (C.i 0 p a x) = C.proj r p a x :=
  quotientEquiv_apply _ _ _ _ _ _

include hv in
lemma no_incoming (hr : 1 ≤ r) (x : C.E p a) : x ∈ C.B r p a ↔ x = 0 := by
  suffices aux : ∀ t : ℕ, x ∈ C.B (1+t) p a ↔ x = 0 by
    simpa only [show 1+((r-1).toNat : ℤ) = r by omega] using aux (r-1).toNat
  intro t
  induction t with
  | zero => simpa using C.memB_one p a x
  | succ t ih =>
    rw [Nat.cast_succ,← add_assoc]
    refine ⟨fun hx => ?_,fun e => e.symm ▸ Submodule.zero_mem _⟩
    let z : C.Z (1+t) p a := ⟨x,C.B_le_Z _ _ _ _ hx⟩
    let q := p-(1+t)
    have hq : q+(1+t) = p := by unfold q; omega
    have ha : a-1+1 = a := by omega
    obtain ⟨y,hy⟩ := (C.mem_range_d (by omega) hq ha z).mpr hx
    rw [(C.zero_of_first (hv q) (1+t)).elim y 0,map_zero] at hy
    exact ih.mp ((C.π_eq_zero z).mp hy.symm)

def toFirst (hr : 1 ≤ r) : C.P r p a →ₗ[R] C.E p a :=
  descend (C.π r p a) (C.Z r p a).subtype (C.π_surj _ _ _)
    fun z hz => (C.no_incoming hv hr z.val).mp ((C.π_eq_zero z).mp hz)

lemma toFirst_apply (hr : 1 ≤ r) (z : C.Z r p a) :
    C.toFirst hv hr (C.π r p a z) = z.val :=
  descend_apply _ _ _ _ _

lemma toFirst_injective (hr : 1 ≤ r) : Function.Injective (C.toFirst (p:=p) hv hr) := by
  intro x y
  obtain ⟨z,rfl⟩ := C.π_surj _ _ _ x
  obtain ⟨w,rfl⟩ := C.π_surj _ _ _ y
  rw [C.toFirst_apply,C.toFirst_apply]
  exact fun e => congrArg _ (Subtype.ext e)

/-- If the preceding total degree vanishes already on page one, the
critical edge embeds into the first page, with no boundary quotient. -/
def edge : C.D 0 a →ₗ[R] C.E p a :=
  (C.toFirst hv (r:=max m p+1) (by omega)).comp (C.sole h hp hc (by omega) (by omega)).toLinearMap

lemma edge_apply (x : C.D p a) : C.edge h hp hc hv (C.i 0 p a x) = C.j p a x := by
  rw [edge,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,C.sole_apply,proj,LinearMap.comp_apply,
    C.toFirst_apply]
  rfl

lemma edge_injective : Function.Injective (C.edge h hp hc hv) :=
  (C.toFirst_injective hv (r:=max m p+1) (by omega)).comp (LinearEquiv.injective _)

lemma Hom.edge {C' : Couple R} (u : C.Hom C') (h' : C'.Bounded m)
    (hc' : C'.Concentrated p a) (hv' : ∀ q, Subsingleton (C'.E q (a-1))) (x : C.D 0 a) :
    u.E p a (C.edge h hp hc hv x) = C'.edge h' hp hc' hv' (u.D 0 a x) := by
  obtain ⟨y,rfl⟩ := C.column_surj h hp hc x
  rw [C.edge_apply,u.i _ _ _ hp,C'.edge_apply,u.j]

end Couple
end IsoComm.V23.Page
