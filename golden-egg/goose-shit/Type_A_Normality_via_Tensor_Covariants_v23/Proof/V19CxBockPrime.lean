import Proof.V19CxBockStep
import Mathlib.RingTheory.Ideal.Colon

/-!
# Prime obstruction in the first nonexact degree
-/

noncomputable section
namespace IsoComm.V19.Bock
open RingTheory.Sequence
open scoped Classical

variable {R : Type} [CommRing R]

namespace Diagram
variable (D : Diagram R)

def Vanishes (P : Ideal R) (a : ℕ) : Prop :=
  ∀ x, D.Cycle [] a x → ∃ b ∉ P, D.Bound [] a (b • x)

def annih (a : ℕ) (x : D.A (a+1)) : Ideal R := (LinearMap.range (D.d a)).colon {x}

lemma mem_annih {a : ℕ} {x : D.A (a+1)} {b : R} :
    b ∈ D.annih a x ↔ D.Bound [] a (b • x) := by
  rw [annih,Submodule.mem_colon_singleton,bound_nil,LinearMap.mem_range]

variable [hR : IsNoetherianRing R]

theorem prime_obstruction (a : ℕ) (h : ¬D.Exact [] a) :
    ∃ P : Ideal R, P.IsPrime ∧ D.Obstruction P [] a ∧ ¬ D.Vanishes P a := by
  unfold Exact at h
  push Not at h
  obtain ⟨x,hx,hnb⟩ := h
  have hn : D.annih a x ≠ ⊤ := by
    intro ht
    apply hnb
    simpa only [one_smul] using (D.mem_annih (b:=1)).mp (show 1 ∈ D.annih a x by simp [ht])
  obtain ⟨P,⟨hp,y,hy,rfl⟩,hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr hR {I : Ideal R |
      I ≠ ⊤ ∧ ∃ u, D.Cycle [] a u ∧ I = D.annih a u} ⟨_, hn,x,hx,rfl⟩
  refine ⟨_, ⟨hp,?_⟩, ⟨y,hy,?_,fun _ hb => D.mem_annih.mp hb⟩,?_⟩
  · intro b c hbc
    rw [or_iff_not_imp_left]
    intro hb
    have hw : D.Cycle [] a (b • y) := by
      rw [cycle_nil,map_smul,(D.cycle_nil _ _).mp hy,smul_zero]
    have hn' : D.annih a (b • y) ≠ ⊤ := by
      intro ht
      apply hb
      rw [annih,Submodule.mem_colon_singleton]
      have h1 : 1 ∈ D.annih a (b • y) := by simp [ht]
      rwa [annih,Submodule.mem_colon_singleton,one_smul] at h1
    have hle : D.annih a y ≤ D.annih a (b • y) := by
      intro r hr
      rw [annih,Submodule.mem_colon_singleton] at hr ⊢
      rw [smul_comm]
      exact Submodule.smul_mem _ b hr
    rw [hle.eq_of_not_lt (hmax _ ⟨hn',_,hw,rfl⟩)]
    rw [annih,Submodule.mem_colon_singleton,smul_comm,smul_smul]
    exact Submodule.mem_colon_singleton.mp hbc
  · intro hb
    apply hp
    apply (Ideal.eq_top_iff_one _).mpr
    rw [mem_annih,one_smul]
    exact hb
  · intro hv
    obtain ⟨b,hb,hb'⟩ := hv y hy
    exact hb (D.mem_annih.mpr hb')

theorem exact_of_no_obstruction (h0 : D.Exact [] 0)
    (h : ∀ (P : Ideal R) [P.IsPrime] (a : ℕ), 0 < a → (∀ j < a, D.Exact [] j) →
      D.Obstruction P [] a → ¬ D.Vanishes P a → False) :
    ∀ a, D.Exact [] a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ha : 0 < a
    · by_contra hn
      obtain ⟨P,hp,ho,hv⟩ := D.prime_obstruction a hn
      exact h P a ha ih ho hv
    · rwa [show a = 0 by omega]

end Diagram

end IsoComm.V19.Bock

