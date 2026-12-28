import Proof.V19CxGlobalEquiv
import Proof.V19CxPoly

/-!
# Exchanging spectator and ordered coordinates
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Coloring MvPolynomial

def exchange (n m : ℕ) : R n m ≃ₐ[ℂ] R m n :=
  renameEquiv ℂ (Equiv.sumComm _ _)

lemma exchange_symm (n m : ℕ) : (exchange n m).symm = exchange m n := rfl

@[simp] lemma exchange_zx (m : ℕ) (i : Fin n) : exchange n m (zx m i) = px m i := rename_X _ _
@[simp] lemma exchange_zy (m : ℕ) (i : Fin n) : exchange n m (zy m i) = py m i := rename_X _ _
@[simp] lemma exchange_px (n : ℕ) (k : Fin m) : exchange n m (px n k) = zx n k := rename_X _ _
@[simp] lemma exchange_py (n : ℕ) (k : Fin m) : exchange n m (py n k) = zy n k := rename_X _ _

def label (k : Fin m) (i : Fin n) : Labels n m :=
  fun l => if l = k then .inl i else .inr l

lemma valid_label (k : Fin m) (i : Fin n) : Cx.Valid {k} (label k i) := by
  constructor
  · simp [label]
  · exact fun l hl => ite_eq_right (mt (Finset.mem_singleton.mpr) hl)

lemma only_label {k : Fin m} {c : Labels n m} (hc : Cx.Valid {k} c) :
    ∃ i, c = label k i := by
  obtain ⟨i,hi⟩ := hc.active k (Finset.mem_singleton_self _)
  refine ⟨i,?_⟩
  funext l
  by_cases hl : l = k
  · subst l; simp [label,hi]
  exact (hc.free l (by simpa using hl)).trans (ite_eq_right hl).symm

lemma exchange_ev (k : Fin m) (i : Fin n) (p : R n m) :
    exchange n m (ev (label k i) p) = graph k i (exchange n m p) := by
  suffices (exchange n m).toAlgHom.comp (ev (label k i)) =
      (graph k i).comp (exchange n m).toAlgHom from DFunLike.congr_fun this p
  apply MvPolynomial.algHom_ext
  rintro ((j|j)|(l|l))
  · simp [exchange,graph,repl]
  · simp [exchange,graph,repl]
  · by_cases h : l = k <;> simp [exchange,graph,repl,label,h,varX]
  · by_cases h : l = k <;> simp [exchange,graph,repl,label,h,varY]

def unionIdeal (n m : ℕ) : Ideal (R n m) := ⨅ k : Fin m, graphIdeal n {k}

theorem mem_union {p : R n m} :
    p ∈ unionIdeal n m ↔ ∀ k : Fin m, ∀ i : Fin n, ev (label k i) p = 0 := by
  rw [unionIdeal,Submodule.mem_iInf]
  constructor
  · exact fun h k i => mem_graphIdeal.mp (h k) _ (valid_label k i)
  · intro h k
    apply mem_graphIdeal.mpr
    intro c hc
    obtain ⟨i,rfl⟩ := only_label hc
    exact h k i

theorem exchange_union {p : R n m} :
    exchange n m p ∈ supportIdeal n Finset.univ ↔ p ∈ unionIdeal n m := by
  rw [mem_supportIdeal,mem_union]
  simp only [Finset.mem_univ,forall_const,← exchange_ev,map_eq_zero_iff _ (exchange n m).injective]

end IsoComm.V19.Hilb.Incidence
