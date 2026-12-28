import Proof.V19SymmContract
import Proof.V19CxPoly

/-!
# Localizing the complex of reduced polygraphs

A common polynomial denominator kills all labels incompatible with a
given prime. It works for all degrees of the cube at once.
-/

noncomputable section
namespace IsoComm.V19.Cx.Symm

open Coloring MvPolynomial
open scoped Classical
variable {n m a : ℕ} {P : Ideal (TestPoly n m)}

def component (a : ℕ) (F : Row n m) : polyTerm n m a :=
  fun D => polyPack n D.1 (F D.1)

lemma component_surj (a n m : ℕ) : Function.Surjective
    (component a : Row n m → polyTerm n m a) := by
  intro x
  choose p hp using fun D : Cell m a => polyPack_surjective n D.1 (x D)
  refine ⟨fun D => if h : D.card = a then p ⟨D,h⟩ else 0, ?_⟩
  funext D
  simp only [component, dite_eq_left D.2]
  exact hp D

lemma component_d (a : ℕ) (F : Row n m) :
    (polyCube n m).d a (component a F) = component (a+1) (bd F) := by
  funext D
  rw [Cube.d_apply]
  change ∑ k : ↥D.1, sign (TestPoly n m) D.1 k.val •
      polyMap n (without_subset D k) (polyPack n (without D k).1 (F (D.1.erase k.val))) =
      polyPack n D.1 (bd F D.1)
  conv_rhs => rw [bd,← Finset.sum_coe_sort, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [polyMap_pack, ← smul_eq_mul, map_smul]

variable [P.IsPrime]

theorem good_denominator (P : Ideal (TestPoly n m)) [P.IsPrime] :
    ∃ u ∈ P.primeCompl, ∀ (c : Labels n m) (D), Valid D c → ¬Matches P c → ev c u = 0 := by
  have H (c : Labels n m) :
      ∃ f ∈ P.primeCompl, ∀ D, Valid D c → ¬Matches P c → ev c f = 0 := by
    by_cases hv : (∃ D, Valid D c) ∧ ¬Matches P c
    · obtain ⟨D,hD⟩ := hv.1
      obtain ⟨f,hf,he⟩ := bad_difference P c hD hv.2
      exact ⟨f,hf,fun _ _ _ => he⟩
    · exact ⟨1,P.primeCompl.one_mem,fun D h₁ h₂ => (hv ⟨⟨D,h₁⟩,h₂⟩).elim⟩
  choose f hf he using H
  refine ⟨∏ c, f c, P.primeCompl.prod_mem (fun i _ => hf i), ?_⟩
  intro c D hv hn
  rw [map_prod,Finset.prod_eq_zero (Finset.mem_univ c) (he c D hv hn)]

lemma local_eq (s : P.primeCompl) {F G : Row n m}
    (h : ∀ D : Finset (Fin m), D.card = a → ∀ c, Valid D c → Matches P c →
      ev c (F D) = ev c (G D)) :
    LocalizedModule.mk (component a F) s = LocalizedModule.mk (component a G) s := by
  obtain ⟨u,hu,hgood⟩ := good_denominator P
  have eu : u • component a F = u • component a G := by
    funext D
    change u • polyPack n D.1 (F D.1) = u • polyPack n D.1 (G D.1)
    rw [← map_smul,← map_smul,← sub_eq_zero,← map_sub,polyPack_eq_zero]
    intro c hc
    rw [smul_eq_mul,smul_eq_mul,map_sub,map_mul,map_mul]
    by_cases hm : Matches P c
    · rw [h _ D.2 c hc hm,sub_self]
    · rw [hgood c D.1 hc hm,zero_mul,zero_mul,sub_self]
  apply LocalizedModule.mk_eq.mpr
  refine ⟨⟨u,hu⟩,?_⟩
  change u • (s : TestPoly n m) • component a F = u • (s : TestPoly n m) • component a G
  rw [smul_comm u,smul_comm u,eu]

lemma local_zero {s : P.primeCompl} {F : Row n m}
    (h : LocalizedModule.mk (component a F) s = 0)
    {D : Finset (Fin m)} (hd : D.card = a) {c : Labels n m}
    (hc : Valid D c) (hm : Matches P c) : ev c (F D) = 0 := by
  rw [← LocalizedModule.zero_mk (1 : P.primeCompl), LocalizedModule.mk_eq] at h
  obtain ⟨u,hu⟩ := h
  rw [one_smul,smul_zero,smul_zero] at hu
  have e : (u : TestPoly n m) • polyPack n D (F D) = 0 := congrFun hu ⟨D,hd⟩
  rw [← map_smul,polyPack_eq_zero] at e
  have h' := e c hc
  rw [smul_eq_mul,map_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left (outside hm u.property)

end IsoComm.V19.Cx.Symm
