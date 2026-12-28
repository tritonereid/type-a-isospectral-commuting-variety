import Proof.V19Graph
import Mathlib.RingTheory.Ideal.Operations

/-!
# Products of the universal ideals

Keep intersections as submodules of one function field, so the maps
of the Čech complex are literal inclusions of regular sections.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

def idealProduct (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :
    Ideal (ordered n m S) := ∏ i ∈ J, universal S i

theorem restrict_ideal (h : S ⊆ T) (J : Finset (Fin n)) {x : ordered n m S}
    (hx : x ∈ idealProduct S J) :
    Subalgebra.inclusion (ordered_mono h) x ∈ idealProduct T J := by
  induction J using Finset.induction_on generalizing x with
  | empty =>
    simp [idealProduct,Ideal.one_eq_top]
  | @insert i J hi ih =>
    rw [idealProduct,Finset.prod_insert hi] at hx ⊢
    refine Submodule.mul_induction_on hx (fun u hu v hv => ?_) (fun a b ha hb => ?_)
    · rw [map_mul]
      exact Ideal.mul_mem_mul (show Subalgebra.inclusion (ordered_mono h) u ∈
        universal T i from fun k => hu k) (ih hv)
    · rw [map_add]
      exact add_mem ha hb

def sections (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :
    Submodule (R n m) (K n m) :=
  Submodule.map (ordered n m S).val.toLinearMap ((idealProduct S J).restrictScalars (R n m))

variable {J : Finset (Fin n)} {x y : K n m}

lemma in_sections :
    x ∈ sections S J ↔ ∃ z ∈ idealProduct S J, (z : K n m) = x := Iff.rfl

lemma in_ideal (x : ordered n m S) :
    (x : K n m) ∈ sections S J ↔ x ∈ idealProduct S J := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact (show z = x from Subtype.ext he) ▸ hz
  · exact fun h => ⟨x,h,rfl⟩

lemma sections_mono (h : S ⊆ T) : sections S J ≤ sections T J := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,restrict_ideal h _ hz,rfl⟩

lemma reg_section (hx : x ∈ sections S J) : x ∈ ordered n m S := by
  obtain ⟨z,_,rfl⟩ := in_sections.mp hx
  exact z.property

lemma mul_section (hx : x ∈ ordered n m S) (hy : y ∈ sections S J) :
    x*y ∈ sections S J := by
  obtain ⟨z,hz,rfl⟩ := in_sections.mp hy
  exact ⟨_,Ideal.mul_mem_left _ (⟨x,hx⟩ : ordered n m S) hz,rfl⟩

theorem sections_empty (S : Finset (Fin (count n m))) :
    sections S ∅ = (ordered n m S).toSubmodule := by
  apply le_antisymm (fun _ => reg_section)
  intro x hx
  exact ⟨⟨x,hx⟩,by simp [idealProduct,Ideal.one_eq_top],rfl⟩

theorem sections_singleton (i : Fin n) :
    x ∈ sections S {i} ↔ x ∈ ordered n m S ∧ ∀ k, vanishes i k x := by
  rw [in_sections,idealProduct, Finset.prod_singleton]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.property,hz⟩
  · exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩

theorem prod_section (x : Fin n → K n m) (hx : ∀ i ∈ J, x i ∈ sections S {i}) :
    ∏ i ∈ J, x i ∈ sections S J := by
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,sections_empty]
    exact (ordered n m S).one_mem
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi]
    obtain ⟨a,ha,hv⟩ := in_sections.mp (hx i (Finset.mem_insert_self i J))
    obtain ⟨b,hb,hw⟩ := in_sections.mp (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))
    rw [idealProduct,Finset.prod_singleton] at ha
    rw [in_sections,idealProduct,Finset.prod_insert hi]
    exact ⟨_,Ideal.mul_mem_mul ha hb,by rw [← hv,← hw]; rfl⟩

end IsoComm.V19.Hilb
