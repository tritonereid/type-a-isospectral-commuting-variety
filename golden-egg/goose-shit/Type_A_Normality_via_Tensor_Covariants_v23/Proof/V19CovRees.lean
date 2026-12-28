import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The natural grading on the Rees algebra

Its degree d summand consists of the monomials with coefficient in Iᵈ.
The direct-sum inverse is certified by extracting coefficients.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Rees
open Polynomial DirectSum
open scoped Classical
variable {R : Type} [CommRing R] (I : Ideal R)

abbrev ReesRing (I : Ideal R) := ↥(reesAlgebra I)

def piece (d : ℕ) : Submodule R (ReesRing I) where
  carrier := {x | ∃ r : R, x.val = monomial d r}
  zero_mem' := ⟨0,(map_zero _).symm⟩
  add_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,by rw [map_add,← hr,← hs];rfl⟩
  smul_mem' := by
    rintro a x ⟨r,hr⟩
    exact ⟨a • r,by rw [← smul_monomial,← hr];rfl⟩

lemma monic {d : ℕ} {x : ReesRing I} (h : x ∈ piece I d) :
    x.val = monomial d (x.val.coeff d) := by
  obtain ⟨a,ha⟩ := h
  rw [ha,coeff_monomial_same]

lemma mono_mem {d : ℕ} {x : ReesRing I} {r : R} (h : x.val = monomial d r) :
    x ∈ piece I d := ⟨r,h⟩

theorem multiplicative : SetLike.GradedMonoid (piece I) where
  one_mem := ⟨1,monomial_zero_one.symm⟩
  mul_mem := by
    rintro i j x y ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r*s,by rw [← monomial_mul_monomial,← hr,← hs];rfl⟩

lemma coeff_sum (p : ⨁ i, piece I i) (d : ℕ) :
    (DirectSum.coeAddMonoidHom (piece I) p).val.coeff d = (p d).val.val.coeff d := by
  induction p using DirectSum.induction_on with
  | zero => rw [map_zero,DirectSum.zero_apply];rfl
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of]
    by_cases h : d = i
    · subst d;rw [DirectSum.of_eq_same]
    rw [DirectSum.of_eq_of_ne _ _ _ h,monic I x.property]
    change (monomial i _).coeff d = (0 : R[X]).coeff d
    simp [coeff_monomial,Ne.symm h]
  | add x y hx hy =>
    rw [map_add,DirectSum.add_apply,Subalgebra.coe_add,coeff_add,hx,hy]
    exact (coeff_add _ _ _).symm

theorem internal : DirectSum.IsInternal (piece I) := by
  constructor
  · intro x y h
    apply DFinsupp.ext
    intro i
    apply Subtype.ext
    apply Subtype.ext
    rw [monic I (x i).property,monic I (y i).property,← coeff_sum,← coeff_sum,h]
  · intro f
    let z (i) : piece I i :=
      ⟨⟨_,reesAlgebra.monomial_coeff_mem f i⟩,f.val.coeff i,rfl⟩
    refine ⟨∑ i ∈ f.val.support, DirectSum.of (fun i => ↥(piece I i)) i (z i),?_⟩
    simp only [map_sum,DirectSum.coeAddMonoidHom_of]
    exact (reesAlgebra.as_sum_support f).symm

instance grading : GradedAlgebra (piece I) := by
  let := multiplicative I
  exact (internal I).gradedAlgebra

variable {I}

def elem {d : ℕ} (x : R) (hx : x ∈ I^d) : ReesRing I :=
  ⟨monomial d x,reesAlgebra.monomial_mem.mpr hx⟩

lemma elem_mem {d : ℕ} (x : R) (hx : x ∈ I^d) : elem x hx ∈ piece I d := ⟨_,rfl⟩

def linear (x : R) (hx : x ∈ I) : ReesRing I :=
  elem (d := 1) x (by rwa [pow_one])

lemma linear_mem (x : R) (hx : x ∈ I) : linear x hx ∈ piece I 1 := ⟨_,rfl⟩

lemma linear_ne_zero {x : R} (hx : x ∈ I) (h : x ≠ 0) : linear x hx ≠ 0 := by
  intro he
  have he' : monomial 1 x = 0 := congrArg Subtype.val he
  exact h (by simpa using congrArg (fun p : R[X] => p.coeff 1) he')

end IsoComm.V19.Hilb.Rees
