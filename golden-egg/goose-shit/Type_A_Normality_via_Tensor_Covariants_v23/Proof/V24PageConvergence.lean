import Proof.V24PageFiltration

/-! # Finite convergence to the associated graded module -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

variable {m r p a : ℤ} (h : C.Bounded m) (hp : 0 ≤ p) (hr : m < r)

include h in
lemma proj_surj (hs : m < p+r) (a : ℤ) : Function.Surjective (C.proj r p a) := by
  intro x
  obtain ⟨z,rfl⟩ := C.π_surj _ _ _ x
  obtain ⟨y,hy⟩ := C.memZ.mp z.property
  rw [(h.upper (p+r) _ hs).elim y 0,map_zero] at hy
  obtain ⟨w,hw⟩ := (C.jk p a _ rfl _).mp hy.symm
  exact ⟨w,congrArg (C.π r p a) (Subtype.ext hw)⟩

def filtered : C.D p a →ₗ[R] C.F p a :=
  (C.i 0 p a).codRestrict _ fun x => by
    rw [C.F_of_nonneg hp]
    exact ⟨x,rfl⟩

lemma filtered_surj : Function.Surjective (C.filtered (a:=a) hp) := by
  rintro ⟨x,hx⟩
  rw [C.F_of_nonneg hp] at hx
  obtain ⟨y,rfl⟩ := hx
  exact ⟨y,rfl⟩

abbrev graded : C.D p a →ₗ[R] C.gr p a := (C.grπ p a).comp (C.filtered hp)

lemma graded_surj : Function.Surjective (C.graded (a:=a) hp) :=
  ((C.F (p+1) a).comap (C.F p a).subtype).mkQ_surjective.comp (C.filtered_surj hp)

include h in
lemma proj_graded_zero (hs : p < r) (x : C.D p a) :
    C.proj r p a x = 0 ↔ C.graded hp x = 0 := by
  rw [C.proj_eq_zero,C.memB,graded,LinearMap.comp_apply,C.gr_zero,
    C.F_of_nonneg (p:=p+1) (by omega)]
  change _ ↔ C.i 0 p a x ∈ (C.i 0 (p+1) a).range
  constructor
  · rintro ⟨z,hz,hj⟩
    have hz' : C.i 0 p a z = 0 := by
      apply (h.lower (p+1-r) 0 a (by omega) le_rfl).injective
      rw [C.i_comp _ _ _ _ (by omega) hp, hz, map_zero]
    obtain ⟨y,hy⟩ := (C.ij p a (x-z)).mp (by rw [map_sub,hj,sub_self])
    exact ⟨y,by rw [← C.i_comp 0 p (p+1) a hp (by omega),hy,map_sub,hz',sub_zero]⟩
  · rintro ⟨y,hy⟩
    refine ⟨x-C.i p (p+1) a y,?_,?_⟩
    · rw [← C.i_comp (p+1-r) 0 p a (by omega) hp,map_sub,C.i_comp 0 p _ _ hp (by omega),
        hy,sub_self,map_zero]
    · rw [map_sub,(C.ij _ _).apply_apply_eq_zero,sub_zero]

/-- The identification on a column where every differential has stabilized. -/
def limit (hs : p < r) (a : ℤ) : C.P r p a ≃ₗ[R] C.gr p a :=
  quotientEquiv (C.proj r p a) (C.graded hp) (C.proj_surj h (by omega) a)
    (C.graded_surj hp) (C.proj_graded_zero h hp hs)

lemma limit_apply (hs : p < r) (x : C.D p a) :
    C.limit h hp hr hs a (C.proj r p a x) = C.graded hp x :=
  quotientEquiv_apply _ _ _ _ _ _

include h in
lemma gr_trivial_outside (hn : p < 0 ∨ m < p) (a : ℤ) : Subsingleton (C.gr p a) := by
  rw [C.gr_trivial]
  by_cases h' : p < 0
  · rw [C.full (p:=p) (by omega),C.full (p:=p+1) (by omega)]
  · rw [C.separated h (p:=p) (by omega) (by omega),C.separated h (p:=p+1) (by omega) (by omega)]

/-- Every page above the width of a finite filtration is the associated graded. -/
def convergence (h : C.Bounded m) (hr : m < r) (u a : ℤ) : C.P r u a ≃ₗ[R] C.gr u a := by
  by_cases hu : u < 0 ∨ m < u
  · have hz := C.outside h hu r a
    have hv := C.gr_trivial_outside h hu a
    exact LinearEquiv.ofBijective 0 ⟨fun _ _ _ => hz.elim _ _,fun y => ⟨0,hv.elim _ y⟩⟩
  · exact C.limit h (le_of_not_gt (not_or.mp hu).1) hr (lt_of_le_of_lt (le_of_not_gt (not_or.mp hu).2) hr) a

/-- Strong convergence on every bidegree, including negative columns. -/
def convergenceIso (x : ℤ × ℤ) (hr1 : 1 ≤ r) :
    (C.spectral.page r hr1).X x ≅ ModuleCat.of R (C.gr x.1 (total x)) :=
  (C.convergence h hr _ _).toModuleIso

end Couple
end IsoComm.V23.Page
