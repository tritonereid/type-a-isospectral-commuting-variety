import Proof.LayerMatch
import Proof.DetCriterion
import Proof.PivotDefect

/-!
# Straightening at one pair

A product of layers satisfies the specified arc condition and has fixed
column degrees. A lexicographic induction then reduces straightening to
constructing the leading term of each such product.
-/

noncomputable section
namespace IsoComm.Chart
open MvPolynomial MonomialOrder
open scoped MonomialOrder

variable {n r d : ℕ} {i j : Fin n} {P Q : PolyR n r}

theorem Generated.columnWeight_zero (h : Generated 0 P) :
    IsWeightedHomogeneous (columnWeight n r) P 0 := by
  generalize he : (0 : ℕ) = e at h
  induction h with
  | zero => exact isWeightedHomogeneous_zero ℂ _ _
  | const => exact isWeightedHomogeneous_C _ _
  | add _ _ h k => exact (h he).add (k he)
  | x i _ h => simpa [columnWeight] using
      (h he).mul (isWeightedHomogeneous_X ℂ (columnWeight n r) (.inr (.inl i)))
  | y i _ h => simpa [columnWeight] using
      (h he).mul (isWeightedHomogeneous_X ℂ (columnWeight n r) (.inr (.inr i)))
  | det => cases he

theorem layer_weight (hij : i ≠ j) (w : Fin n → Fin r) (u v : Fin r) (t : Option Bool) :
    IsWeightedHomogeneous (columnWeight n r) (layer i j w u v t) (fun _ => 1) := by
  have hg (a : Fin r) (k : Fin n) :
      IsWeightedHomogeneous (columnWeight n r) (X (gVar a k) : PolyR n r) (Pi.single k 1) :=
    isWeightedHomogeneous_X ℂ (columnWeight n r) _
  have hx (k : Fin n) :
      IsWeightedHomogeneous (columnWeight n r) (X (xVar k) : PolyR n r) 0 :=
    isWeightedHomogeneous_X ℂ (columnWeight n r) _
  have hy (k : Fin n) :
      IsWeightedHomogeneous (columnWeight n r) (X (yVar k) : PolyR n r) 0 :=
    isWeightedHomogeneous_X ℂ (columnWeight n r) _
  have hc : IsWeightedHomogeneous (columnWeight n r) (core i j u v t)
      (Pi.single i 1 + Pi.single j 1) := by
    have h := (hg u i).mul (hg v j)
    rcases t with _|(_|_)
    · exact h.sub ((hg v i).mul (hg u j))
    · simpa only [core, add_zero] using h.mul ((hy j).sub (hy i))
    · simpa only [core, add_zero] using h.mul ((hx j).sub (hx i))
  have h := (IsWeightedHomogeneous.prod (exterior i j) _ _ (fun k _ => hg (w k) k)).mul hc
  convert h using 1 <;> try rfl
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;>
    simp [Finset.sum_apply,Pi.single_apply,exterior,hi,hj,hij,hij.symm]

theorem PairSpan.weight (hij : i ≠ j) (h : PairSpan i j d P) :
    IsWeightedHomogeneous (columnWeight n r) P (fun _ => d) := by
  induction h with
  | base h => exact h.columnWeight_zero
  | layer w u v t => exact layer_weight hij w u v t
  | zero => exact isWeightedHomogeneous_zero ℂ _ _
  | mul _ _ h k => exact h.mul k
  | add _ _ h k => exact h.add k


theorem layer_pair (hij : i ≠ j) (w : Fin n → Fin r) (u v : Fin r) (t : Option Bool) :
    AtPair i j 1 (layer i j w u v t) := by
  intro g a b c z z'
  unfold pairPolynomial layer
  rw [map_mul, pow_one]
  apply dvd_mul_of_dvd_right
  rw [Polynomial.X_dvd_iff]
  rcases t with _|(_|_) <;>
    simp [core,pairVar,gVar,xVar,yVar,hij]
  ring

theorem PairSpan.atPair (hij : i ≠ j) (h : PairSpan i j d P) : AtPair i j d P := by
  induction h with
  | base => intro g a b c u v; simp
  | layer w u v t => exact layer_pair hij w u v t
  | zero => intro g a b c u v; simp [pairPolynomial]
  | mul _ _ h k =>
    intro g a b c u v
    rw [pow_add,pairPolynomial,map_mul]
    exact mul_dvd_mul (h g a b c u v) (k g a b c u v)
  | add _ _ h k =>
    intro g a b c u v
    rw [pairPolynomial,map_add]
    exact dvd_add (h g a b c u v) (k g a b c u v)

theorem PairSpan.C_mul (h : PairSpan i j d P) (c : ℂ) : PairSpan i j d (C c * P) := by
  simpa only [zero_add] using (PairSpan.base (i := i) (j := j) (Generated.const c)).mul h

theorem AtPair.sub (h : AtPair i j d P) (k : AtPair i j d Q) : AtPair i j d (P-Q) := by
  intro g a b c u v
  rw [pairPolynomial,map_sub]
  exact dvd_sub (h g a b c u v) (k g a b c u v)


theorem lead_defect (hij : i ≠ j) (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d))
    (hp : AtPair i j d P) (hP : P ≠ 0) :
    let m := (pairOrder (r := r) i j).degree P
    defect (fun a => m (gVar a i)) (fun a => m (gVar a j)) ≤
      m (xVar j) + m (yVar j) := by
  refine hp.defect_le hij hw (degree_mem_support hP) ?_ ?_ ?_
  · intro q hq
    by_contra! h
    exact (not_lt_of_ge (le_degree (m := pairOrder i j) hq))
      (pair_lt (xVar j) h (fun _ h' => (key_x h').elim))
  · intro q hq hx c hg
    by_contra! h
    apply (not_lt_of_ge (le_degree (m := pairOrder i j) hq))
    apply pair_lt (gVar c i) h
    intro s hs
    rcases key_g c hs with rfl|⟨a,ha,rfl⟩
    · exact hx.symm
    · exact (hg a ha).symm
  · intro q hq hx hg
    by_contra! h
    apply (not_lt_of_ge (le_degree (m := pairOrder i j) hq))
    apply pair_lt (yVar j) h
    intro s hs
    rcases key_y hs with rfl|⟨a,rfl⟩
    · exact hx.symm
    · exact (hg a).symm

private lemma lower_term {σ : Type*} (o : MonomialOrder σ) {P Q : MvPolynomial σ ℂ}
    (hQ : o.Monic Q) (he : o.degree Q = o.degree P)
    (h : P - C (o.leadingCoeff P) * Q ≠ 0) :
    o.degree (P - C (o.leadingCoeff P) * Q) ≺[o] o.degree P := by
  let S := P - C (o.leadingCoeff P) * Q
  have hm : o.degree S ∈ S.support := degree_mem_support h
  have hne (q : σ →₀ ℕ) (hq : q ∈ S.support) : q ≠ o.degree P := by
    rintro rfl
    apply mem_support_iff.mp hq
    unfold S
    rw [AddMonoidAlgebra.coeff_sub, _root_.sub_apply, coeff_C_mul, ← he, hQ.coeff_degree, mul_one, he, leadingCoeff, sub_self]
  have hle : o.degree S ≼[o] o.degree P := by
    apply le_trans degree_sub_le
    refine max_le le_rfl (le_trans degree_mul_le ?_)
    rw [degree_C,zero_add,he]
  exact lt_of_le_of_ne hle (o.toSyn.injective.ne (hne _ hm))

theorem straighten_by_degree (hij : i ≠ j)
    (lead : ∀ m : VarsR n r →₀ ℕ, (∀ k, ∑ a, m (gVar a k) = d) →
      defect (fun a => m (gVar a i)) (fun a => m (gVar a j)) ≤
        m (xVar j) + m (yVar j) → HasLead i j d m)
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d))
    (hp : AtPair i j d P) : PairSpan i j d P := by
  let o : MonomialOrder (VarsR n r) := pairOrder i j
  induction hdeg : o.toSyn (o.degree P) using WellFoundedLT.induction generalizing P with
  | ind a ih =>
  subst a
  by_cases hP : P = 0
  · rw [hP]; exact .zero d
  have hg (k : Fin n) : ∑ a, o.degree P (gVar a k) = d := by
    rw [show (∑ a, o.degree P (gVar a k)) =
      Finsupp.weight (columnWeight n r) (o.degree P) k from (weight_apply _ _).symm]
    exact congrFun (hw (mem_support_iff.mp (o.degree_mem_support hP))) k
  obtain ⟨Q,hQ,hm,he⟩ := lead _ hg (lead_defect hij hw hp hP)
  have hc := hQ.C_mul (o.leadingCoeff P)
  by_cases h : P - C (o.leadingCoeff P) * Q = 0
  · exact (sub_eq_zero.mp h).symm ▸ hc
  have hs := ih _ (lower_term o hm he h) (hw.sub (hc.weight hij)) (hp.sub (hc.atPair hij)) rfl
  simpa only [sub_add_cancel] using hs.add hc

theorem straighten (hij : i ≠ j)
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d))
    (hp : AtPair i j d P) : PairSpan i j d P :=
  straighten_by_degree hij (hasLead_of_defect hij) hw hp

end IsoComm.Chart
