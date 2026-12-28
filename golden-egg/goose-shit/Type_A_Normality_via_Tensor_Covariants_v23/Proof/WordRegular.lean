import Proof.WordYReg
import Proof.GeneratedPair
import Proof.RowSpan

/-!
# From bounded words to the full determinant module

Any finite ideal membership calculation uses polynomials in a common
box of x-exponents. The word basis proves cancellation in that box.
Degree-one interpolation then brings the resulting expression back to
the module of decorated determinants.
-/

noncomputable section
open MvPolynomial RingTheory.Sequence
open scoped Pointwise
namespace IsoComm.Chart
open scoped Row
namespace Word

variable {n r D : ℕ} {P : PolyR n r}

theorem poly_add (F G : Family n r D) : poly (F + G) = poly F + poly G := by
  simp only [poly,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem poly_zero : poly (0 : Family n r D) = 0 := by simp [poly]

theorem poly_smul_X (i : Fin n) (F : Family n r D) :
    poly ((X i : CRT.Ring n) • F) = Row.second i • poly F := by
  rw [Row.smul_eq,Row.second,Row.includeCoeff,rename_X]
  simp only [poly,Pi.smul_apply,smul_eq_mul,map_mul,rename_X,mul_assoc,Finset.mul_sum,yVar]

theorem generated_poly (h : Generated 1 P) :
    ∃ D, ∀ E ≥ D, ∃ F : space n r E, poly F.val = P := by
  let f (q : VarsR n r →₀ ℕ) := Finset.univ.sup fun i => q (xVar i)
  refine ⟨P.support.sup f,fun E hE => ?_⟩
  have hbound (q) (hq : q ∈ P.support) (i) : q (xVar i) ≤ E :=
    (Finset.le_sup (f := fun j => q (xVar j)) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := f) hq).trans hE)
  obtain ⟨F,hF⟩ := poly_exists h.weight hbound
  exact ⟨⟨F,(poly_pair_iff F).mp (hF.symm ▸ h.pair)⟩,hF⟩

def wordSub (n r D : ℕ) (L : List (Fin n)) : Submodule (CRT.Ring n) (space n r D) :=
  Ideal.ofList (L.map (X (R := ℂ))) • ⊤

def polySub (n r : ℕ) (L : List (Fin n)) : Submodule (Row.Coeff n) (PolyR n r) :=
  Ideal.ofList (L.map Row.second) • Row.generated n r 1

theorem lift_polySub (L : List (Fin n)) (h : P ∈ polySub n r L) :
    ∃ D, ∀ E ≥ D, ∃ F ∈ wordSub n r E L, poly F.val = P := by
  induction L generalizing P with
  | nil =>
    simp [polySub] at h
    exact ⟨0,fun _ _ => ⟨0,Submodule.zero_mem _,h.symm ▸ poly_zero⟩⟩
  | cons i L ih =>
    rw [polySub,List.map_cons,Ideal.ofList_cons_smul] at h
    obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨Q,hQ,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hA
    obtain ⟨d,hd⟩ := generated_poly hQ
    obtain ⟨e,he⟩ := ih hB
    refine ⟨max d e,fun E hE => ?_⟩
    obtain ⟨F,hF⟩ := hd E ((le_max_left ..).trans hE)
    obtain ⟨G,hG,hG'⟩ := he E ((le_max_right ..).trans hE)
    refine ⟨(X i : CRT.Ring n) • F + G,?_,?_⟩
    · rw [wordSub,List.map_cons,Ideal.ofList_cons_smul]
      exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem_pointwise_smul F _ _ (Submodule.mem_top),
        _,hG,rfl⟩
    · change poly ((X i : CRT.Ring n) • F.val + G.val) = _
      rw [poly_add,poly_smul_X,hF,hG']

theorem descend_wordSub (h : Interpolation n r 1) (L : List (Fin n)) {F : space n r D}
    (hF : F ∈ wordSub n r D L) : poly F.val ∈ polySub n r L := by
  induction L generalizing F with
  | nil =>
    simp [wordSub] at hF
    subst F
    rw [Submodule.coe_zero,poly_zero]
    exact Submodule.zero_mem _
  | cons i L ih =>
    rw [wordSub,List.map_cons,Ideal.ofList_cons_smul] at hF
    obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp hF
    obtain ⟨G,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hA
    change poly ((X i : CRT.Ring n) • G.val + B.val) ∈ _
    rw [poly_add,poly_smul_X,polySub,List.map_cons,Ideal.ofList_cons_smul]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem_pointwise_smul _ _ _
      (h _ (poly_weight _) ((poly_pair_iff G.val).mpr G.property)),_,ih hB,rfl⟩

end Word

namespace Row
open Word
variable {n r : ℕ}

theorem interpolation_regular (h : Interpolation n r 1) (L : List (Fin n)) (hL : L.Nodup) :
    IsWeaklyRegular (generated n r 1) (L.map second) := by
  constructor
  intro i hi
  have hi' : i < L.length := by simpa using hi
  rw [List.getElem_map,← List.map_take]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro P hP
  rw [Submodule.mem_smul_top_iff] at hP ⊢
  obtain ⟨d,hd⟩ := generated_poly (n := n) (r := r) (P := P.val) P.property
  obtain ⟨e,he⟩ := lift_polySub (n := n) (r := r) (P := second L[i] • P.val) (L.take i) hP
  obtain ⟨F,hF⟩ := hd _ (le_max_left d e)
  obtain ⟨G,hG,hG'⟩ := he _ (le_max_right d e)
  have hFG : (X L[i] : CRT.Ring n) • F = G := by
    apply Subtype.ext
    apply Word.poly_inj
    change poly ((X L[i] : CRT.Ring n) • F.val) = _
    rw [poly_smul_X,hF,hG']
  have hy := (regular_space r (max d e) L hL).regular_mod_prev i (by simpa using hi)
  rw [List.getElem_map,← List.map_take,isSMulRegular_quotient_iff_mem_of_smul_mem] at hy
  rw [← hF]
  exact descend_wordSub h (L.take i) (hy F (by rw [hFG]; exact hG))

end Row
end IsoComm.Chart
