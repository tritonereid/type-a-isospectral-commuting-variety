import Proof.V19CovRees
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# The degree-one projective coordinates of a blowup

A generating family of the ideal gives degree-one generators of the
Rees algebra and spans its irrelevant ideal.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Rees
open Polynomial DirectSum
open scoped Classical
variable {R ι : Type} [CommRing R] {I : Ideal R}

lemma scalar_mem (x : R) : algebraMap R (ReesRing I) x ∈ piece I 0 :=
  ⟨x,(monomial_zero_left (a:=x)).symm⟩

def zeroIso (I : Ideal R) : R ≃+* piece I 0 :=
  RingEquiv.ofBijective (algebraMap R (piece I 0)) (by
    constructor
    · intro x y h
      exact Polynomial.C_injective (congrArg (fun a : piece I 0 => a.val.val) h)
    · intro y
      obtain ⟨x,hx⟩ := y.property
      exact ⟨x,Subtype.ext (Subtype.ext ((monomial_zero_left (a:=x)).symm.trans hx.symm))⟩)

lemma contains_linear {S : Subalgebra R (ReesRing I)}
    (h : ∀ x, ∀ hx : x ∈ I, linear x hx ∈ S) : S = ⊤ := by
  have hl : reesAlgebra I ≤ S.map (reesAlgebra I).val := by
    conv_lhs => rw [← adjoin_monomial_eq_reesAlgebra]
    apply Algebra.adjoin_le
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h x hx,rfl⟩
  apply top_unique
  intro p _
  obtain ⟨q,hq,eq⟩ := hl p.property
  exact (show q = p from Subtype.ext eq) ▸ hq

variable {x : ι → R} (h : Ideal.span (Set.range x) = I)

include h in
lemma coord_in (i : ι) : x i ∈ I := h ▸ Ideal.subset_span (Set.mem_range_self i)

def coord (i : ι) : ReesRing I := linear (x i) (coord_in h i)

lemma coord_degree (i : ι) : coord h i ∈ piece I 1 := linear_mem _ _

lemma generates : Algebra.adjoin R (Set.range (coord h)) = ⊤ := by
  let S := Algebra.adjoin R (Set.range (coord h))
  apply contains_linear
  intro p hp
  have h₀ : ∀ y ∈ Ideal.span (Set.range x), ∀ z : ReesRing I,
      z.val = monomial 1 y → z ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨i,rfl⟩ := hy
      intro z hz
      rw [show z = coord h i from Subtype.ext hz]
      exact Algebra.subset_adjoin (Set.mem_range_self _)
    | zero =>
      intro z hz
      rw [show z = 0 from Subtype.ext (by rw [hz,map_zero];rfl)]
      exact zero_mem _
    | add p q hp hq h₁ h₂ =>
      intro z hz
      have hp' : p ∈ I := h ▸ hp
      have hq' : q ∈ I := h ▸ hq
      rw [show z = linear p hp' + linear q hq' from Subtype.ext (by rw [hz,map_add];rfl)]
      exact add_mem (h₁ _ rfl) (h₂ _ rfl)
    | smul a p hp ih =>
      intro z hz
      have hp' : p ∈ I := h ▸ hp
      rw [show z = a • linear p hp' from Subtype.ext (by rw [hz,← smul_monomial];rfl)]
      exact S.smul_mem (ih _ rfl) a
  exact h₀ p (h.symm ▸ hp) _ rfl

lemma irrelevant : (HomogeneousIdeal.irrelevant (piece I)).toIdeal ≤ Ideal.span (Set.range (coord h)) := by
  intro p hp
  let φ := GradedRing.projZeroRingHom (piece I)
  have hz : φ p = 0 := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hp
  suffices p - φ p ∈ Ideal.span (Set.range (coord h)) by simpa [hz] using this
  have ha : p ∈ Algebra.adjoin R (Set.range (coord h)) := by rw [generates];trivial
  clear hp hz
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    have h0 : φ (coord h i) = 0 :=
      DirectSum.decompose_of_mem_ne (piece I) (coord_degree h i) one_ne_zero
    rw [h0,sub_zero]
    exact Ideal.subset_span (Set.mem_range_self _)
  | algebraMap a =>
    have h0 : φ (algebraMap R (ReesRing I) a) = algebraMap R (ReesRing I) a :=
      DirectSum.decompose_of_mem_same _ (scalar_mem _)
    rw [h0,sub_self]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add,add_sub_add_comm]
    exact add_mem hy hz
  | mul y z _ _ hy hz =>
    rw [map_mul]
    convert add_mem (Ideal.mul_mem_left _ y hz) (Ideal.mul_mem_right (φ z) _ hy) using 1
    ring

end IsoComm.V19.Hilb.Rees
