import Proof.PinDet
import Proof.PinFaithful
import Proof.Graph

/-!
# From a collision-compatible alternating form to one determinant

Its coordinates are polynomials on the ordered points. The collision
equations are exactly the one-output graph conditions, so the extra row
can be supplied by a single polynomial in the two spectral coordinates
and the ordered parameters.
-/

noncomputable section
namespace IsoComm.Chart.Pinned
open Matrix MvPolynomial FischerRows

variable {n r : ℕ}

theorem eval_base (g : Matrix (Fin r) (Fin n) ℂ) (P : PolyR n r) :
    Diag.Base (fun p => eval (values g (eig p)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact .const c
  | add P Q h k => simp only [map_add]; exact h.add k
  | mul_X P s h =>
    simp only [map_mul,eval_X]
    apply h.mul
    rcases s with ⟨a,i⟩|(i|i)
    · exact .const (g a i)
    · exact .first i
    · exact .second i

theorem base_eval {f : Param n → ℂ} (h : Diag.Base f) (r : ℕ) :
    ∃ Q : PolyR n r, Generated 0 Q ∧ ∀ p : Param n, ∀ g, eval (values g (eig p)) Q = f p := by
  induction h with
  | const c => exact ⟨_,.const c,fun _ _ => eval_C c⟩
  | first i => exact ⟨_,.varX i,fun _ _ => eval_X _⟩
  | second i => exact ⟨_,.varY i,fun _ _ => eval_X _⟩
  | add _ _ ha hb =>
    obtain ⟨A,hA,eA⟩ := ha
    obtain ⟨B,hB,eB⟩ := hb
    exact ⟨_,hA.add hB,fun p g => by rw [map_add,eA,eB]⟩
  | mul _ _ ha hb =>
    obtain ⟨A,hA,eA⟩ := ha
    obtain ⟨B,hB,eB⟩ := hb
    exact ⟨_,hA.mul hB,fun p g => by rw [map_mul,eA,eB]⟩

theorem eval_collide {P : PolyR n r} (hw : SlotDegree 1 P) (hp : PairDivisible 1 P)
    (p : Param n) (g : Matrix (Fin r) (Fin n) ℂ)
    {i j : Fin n} (hij : i ≠ j) (ha : p.2.1 i = p.2.1 j) (hb : p.2.2 i = p.2.2 j)
    (hg : ∀ t, g t i = g t j) : eval (values g (eig p)) P = 0 := by
  have h := congrArg (eval (values g (eig p))) ((Word.pair_iff_collapse hw).mp hp i j hij)
  have he : values g (eig p) ∘ Word.collapse i j = values g (eig p) := by
    funext s
    rcases s with ⟨a,k⟩|(k|k) <;> by_cases e : k = j <;>
      simp [values,eig,Word.collapse,gVar,xVar,yVar,CRT.merge,e,Function.uncurry,ha,hb,hg]
  rw [eval_rename,he,map_zero] at h
  exact h

variable {P : PolyR (n+2) (n+1)} {c : Fin (n+1)}

def Shape.coord (h : Shape P c) (p : Param (n+2)) := coordinates (h.form (eig p))

theorem Shape.coordinate_base (h : Shape P c) (i : Fin (n+2)) :
    Diag.Base (fun p => h.coord p i) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Shape.coord,coordinates, Fin.cons_zero]; exact .const 0
  · simp only [Shape.coord,coordinates, Fin.cons_succ,div_eq_mul_inv]
    exact (eval_base (fill c (tests 0 k)) P).mul (.const _)

theorem Shape.coordinate_graph (h : Shape P c) : Diag.Graph h.coord := by
  apply Diag.interpolate h.coordinate_base
  intro p i j ha hb
  by_cases hij : j = i
  · rw [hij]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
  apply (determinant_tests _ i k).mp
  rw [Shape.coord,← coordinates_spec _ (h.constant _)]
  apply eval_collide h.res.column h.res.pair p (fill c (tests i k)) (i.succAbove_ne k).symm ha hb
  intro t
  by_cases ht : t = c
  · subst t; rw [fill_same]
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ht
  rw [fill_other,tests_left,tests_right]

def chooseRow (c : Fin (n+1)) : Fin (n+2) → Fin (n+1) :=
  Fin.cons c (Fin.cons c c.succAbove)

def head (d : ℕ) : Fin (n+2) → ℕ := Fin.cons d (fun _ => 0)

theorem eval_head (c : Fin (n+1)) (a b : ℕ) (p : Param (n+2)) (u : Rows (n+2) n) :
    eval (values (fill c u) (eig p)) (detTerm (chooseRow c) (head a) (head b)) =
      determinant (fun j => p.2.1 j ^ a * p.2.2 j ^ b) u := by
  rw [detTerm,RingHom.map_det]
  change _ = (expanded _ u).det
  congr 1
  ext i j
  refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun k => ?_) t) i <;>
    simp [RingHom.mapMatrix_apply,values,eig,Function.uncurry,chooseRow,head]

theorem graph_det {F : Param (n+2) → Fin (n+2) → ℂ} (hF : Diag.Graph F) (c : Fin (n+1)) :
    ∃ Q : PolyR (n+2) (n+1), Generated 1 Q ∧ ∀ p, ∀ u,
      eval (values (fill c u) (eig p)) Q = determinant (F p) u := by
  have ht := hF.terms
  clear hF
  induction ht with
  | @term f hf a b =>
    obtain ⟨Q,hQ,he⟩ := base_eval hf (n+1)
    refine ⟨_,hQ.det (chooseRow c) (head a) (head b),fun p u => ?_⟩
    rw [map_mul,he,eval_head,← determinant_scale]
    congr 2
    funext j
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  | add _ _ h k =>
    obtain ⟨A,hA,eA⟩ := h
    obtain ⟨B,hB,eB⟩ := k
    refine ⟨_,hA.add hB,fun p u => ?_⟩
    rw [map_add,eA,eB,← determinant_add]
    rfl

theorem Shape.generated (h : Shape P c) : Generated 1 P := by
  obtain ⟨Q,hQ,he⟩ := graph_det h.coordinate_graph c
  have hid : P = Q := by
    apply normalized_ext c h.res.column hQ.weight
    intro p u
    rw [he,Shape.coord,← coordinates_spec _ (h.constant _)]
    rfl
  exact hid.symm ▸ hQ

end IsoComm.Chart.Pinned
