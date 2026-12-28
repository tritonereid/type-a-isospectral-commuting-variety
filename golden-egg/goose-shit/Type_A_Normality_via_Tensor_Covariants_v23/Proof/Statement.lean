import Proof.Finite
import Proof.Sections

/-! The two normality statements and the restriction maps in Theorem 1.1.
All prime spectra have their usual structure sheaves. -/

noncomputable section
open TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
namespace IsoComm

variable {n : ℕ}

def eigASL (i : Fin n) := slRestrict n (eigA i)
def eigBSL (i : Fin n) := slRestrict n (eigB i)

section
variable {A : Type*} [CommRing A] {ι : Type*} [Finite ι]

/-- Every regular function on the indicated open extends uniquely. -/
def Extension (a b : ι → A) : Prop :=
  Function.Bijective ((Spec.structureSheaf A).obj.map
    (homOfLE (show noTripleOpen a b ≤ ⊤ from le_top)).op)

variable [IsDomain A]
local notation "Sec(" U ")" => (Functor.obj (ObjectProperty.FullSubcategory.obj
  (structureSheafInType A A))) (op U)

theorem extension_of_fractions (a b : ι → A) (ha : Function.Injective a)
    (h : ∀ z : FractionRing A, RegularOn (noTriple a b) z →
      ∃ r : A, algebraMap A (FractionRing A) r = z) :
    Extension a b := by
  let U := noTripleOpen a b
  have hu : (⊥ : PrimeSpectrum A) ∈ U := by
    intro i j k hij _ _ hp
    exact hij (ha (sub_eq_zero.mp (Ideal.mem_bot.mp hp.1)))
  have hb : Function.Bijective (algebraMap A Sec(U)) := by
    apply bijective_sections_of_regularOn hu
    intro z hz
    exact h z fun P hp ht => hz P hp fun _ => ht
  have ht : Function.Bijective (algebraMap A Sec(⊤)) :=
    StructureSheaf.algebraMap_obj_top_bijective
  constructor
  · intro x y hxy
    obtain ⟨r, rfl⟩ := ht.surjective x
    obtain ⟨s, rfl⟩ := ht.surjective y
    exact congrArg (algebraMap A Sec(⊤)) (hb.injective hxy)
  · intro σ
    obtain ⟨r, hr⟩ := hb.surjective σ
    exact ⟨algebraMap A Sec(⊤) r, hr⟩

omit [IsDomain A] in
theorem extension_small (hn : n ≤ 2) (a b : Fin n → A) :
    Extension a b := by
  have hu : noTripleOpen a b = ⊤ := by
    apply top_unique
    intro p _ i j k hij hik hjk _
    omega
  suffices ∀ U : Opens (PrimeSpectrum A), U = ⊤ → Function.Bijective
      ((Spec.structureSheaf A).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op) from this _ hu
  rintro _ rfl
  simp
  exact Function.bijective_id
end

/-- Simultaneously required conclusions. The last field includes the
traceless version of the extension assertion as well. -/
def Main (n : ℕ) : Prop :=
  IsIntegrallyClosed (Coord n) ∧ IsIntegrallyClosed (CoordSL n) ∧
  Extension (@eigA n) (@eigB n) ∧ Extension (@eigASL n) (@eigBSL n)

/-- The target for all positive ranks. -/
def Theorem11 : Prop := ∀ n : ℕ, 0 < n → Main n

theorem eigA_injective (n : ℕ) : Function.Injective (@eigA n) := by
  intro i j h
  by_contra ne
  let p : Param n := (1,fun k => if k = i then 1 else 0,0)
  have e := congrArg (value p) h
  change (if i = i then (1:ℂ) else 0) = (if j = i then 1 else 0) at e
  simp [Ne.symm ne] at e

lemma incl_sub_A (i j : Fin n) :
    slIncl n (eigASL i - eigASL j) = eigA i - eigA j := by
  apply Subtype.ext
  funext p
  exact sub_sub_sub_cancel_right (p.2.1 i) (p.2.1 j) (scalarPart p.2.1)

lemma incl_sub_B (i j : Fin n) :
    slIncl n (eigBSL i - eigBSL j) = eigB i - eigB j := by
  apply Subtype.ext
  funext p
  exact sub_sub_sub_cancel_right (p.2.2 i) (p.2.2 j) (scalarPart p.2.2)

theorem eigASL_injective (n : ℕ) : Function.Injective (@eigASL n) := by
  intro i j he
  apply eigA_injective n
  apply sub_eq_zero.mp
  rw [← incl_sub_A, he, sub_self, map_zero]

end IsoComm
