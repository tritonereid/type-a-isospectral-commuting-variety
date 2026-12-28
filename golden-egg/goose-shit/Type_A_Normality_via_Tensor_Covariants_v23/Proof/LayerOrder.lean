import Proof.Layer
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Elimination order for one pair

Use lexicographic order starting with xⱼ, all entries of column i (from
top to bottom), and then yⱼ. Break remaining ties by any enumeration.
-/

noncomputable section
open MvPolynomial MonomialOrder
open scoped MonomialOrder

namespace IsoComm.Chart
variable {n r : ℕ}

def priority (i j : Fin n) : VarsR n r → ℕ
  | .inl (a,k) => if k = i then a.val + 1 else r+2
  | .inr (.inl k) => if k = j then 0 else r+2
  | .inr (.inr k) => if k = j then r+1 else r+2

def pairKey (i j : Fin n) (s : VarsR n r) : ℕ ×ₗ Fin (Fintype.card (VarsR n r)) :=
  toLex (priority i j s, Fintype.equivFin _ s)

def pairOrder (i j : Fin n) : MonomialOrder (VarsR n r) :=
  let ord := LinearOrder.lift' (pairKey (r := r) i j) (fun _ _ h =>
    (Fintype.equivFin _).injective (congrArg (fun t => (ofLex t).2) h))
  @MonomialOrder.lex _ ord (@Finite.to_wellFoundedGT (VarsR n r) _ ord.toPreorder)

variable {i j : Fin n} {d e : ℕ} {m q : VarsR n r →₀ ℕ}

lemma pair_lt (s : VarsR n r) (h : m s < q s)
    (h' : ∀ t, pairKey i j t < pairKey i j s → m t = q t) :
    m ≺[pairOrder i j] q := by
  exact ⟨s,h',h⟩

lemma key_x {s : VarsR n r} (h : pairKey i j s < pairKey i j (xVar j)) : False := by
  rw [Prod.Lex.lt_iff] at h
  rcases s with ⟨a,k⟩ | (k|k) <;>
    by_cases hk : k = j <;> simp [pairKey,xVar,priority,hk] at h <;> split_ifs at h <;> simp at h

lemma key_g {s : VarsR n r} (a : Fin r)
    (h : pairKey i j s < pairKey i j (gVar a i)) :
    s = xVar j ∨ ∃ b < a, s = gVar b i := by
  rw [Prod.Lex.lt_iff] at h
  rcases s with ⟨b,k⟩ | (k|k)
  · by_cases hk : k = i
    · subst k
      right
      refine ⟨b, ?_, rfl⟩
      by_contra! h'
      rcases eq_or_lt_of_le h' with rfl|h'
      · simp [gVar] at h
      · simp [pairKey,gVar,priority] at h
        omega
    · simp [pairKey,priority,gVar,hk] at h
      omega
  · by_cases hk : k = j
    · exact .inl (by rw [hk]; rfl)
    · simp [pairKey,priority,gVar,hk] at h
      omega
  · simp [pairKey,priority,gVar] at h
    split_ifs at h <;> omega

lemma key_y {s : VarsR n r} (h : pairKey i j s < pairKey i j (yVar j)) :
    s = xVar j ∨ ∃ b, s = gVar b i := by
  rw [Prod.Lex.lt_iff] at h
  rcases s with ⟨b,k⟩ | (k|k)
  · by_cases hk : k = i
    · exact .inr ⟨b,by rw [hk]; rfl⟩
    · simp [pairKey,priority,yVar,hk] at h
  · by_cases hk : k = j
    · exact .inl (by rw [hk]; rfl)
    · simp [pairKey,priority,yVar,hk] at h
  · by_cases hk : k = j
    · subst k; simp [yVar] at h
    · simp [pairKey,priority,yVar,hk] at h

def HasLead (i j : Fin n) (d : ℕ) (m : VarsR n r →₀ ℕ) : Prop :=
  ∃ P : PolyR n r, PairSpan i j d P ∧ (pairOrder i j).Monic P ∧ (pairOrder i j).degree P = m

theorem HasLead.mul (ha : HasLead i j d m) (hb : HasLead i j e q) :
    HasLead i j (d+e) (m+q) := by
  obtain ⟨P,hP,hP',rfl⟩ := ha
  obtain ⟨Q,hQ,hQ',rfl⟩ := hb
  exact ⟨P*Q, hP.mul hQ, hP'.mul hQ', degree_mul hP'.ne_zero hQ'.ne_zero⟩

theorem HasLead.one (i j : Fin n) : HasLead (r := r) i j 0 0 :=
  ⟨1, .base Generated.one, monic_one, degree_one⟩

theorem HasLead.prod {ι : Type*} {s : Finset ι} {k : ι → ℕ} {f : ι → VarsR n r →₀ ℕ}
    (h : ∀ a ∈ s, HasLead i j (k a) (f a)) :
    HasLead i j (∑ a ∈ s, k a) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact one i j
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun b hb =>
      h _ (Finset.mem_insert_of_mem hb))

theorem HasLead.base (i j : Fin n) (m : VarsR n r →₀ ℕ) (h : ∀ a k, m (gVar a k) = 0) :
    HasLead i j 0 m := by
  refine ⟨monomial m 1, .base ?_, monic_monomial_one, by simp [degree_monomial]⟩
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_sum_type]
  unfold gVar at h
  simp only [h, pow_zero, Finset.prod_const_one, map_one, one_mul]
  exact (Generated.prod_zero fun k _ => (Generated.varX k).pow_zero _).mul
    (Generated.prod_zero fun k _ => (Generated.varY k).pow_zero _)

def extra (j : Fin n) : Option Bool → VarsR n r →₀ ℕ
  | none => 0
  | some true => Finsupp.single (xVar j) 1
  | some false => Finsupp.single (yVar j) 1


private def Head (i j : Fin n) (P : PolyR n r) (m : VarsR n r →₀ ℕ) : Prop :=
  (pairOrder i j).Monic P ∧ (pairOrder i j).degree P = m

private lemma Head.var (i j : Fin n) (a : VarsR n r) : Head i j (X a) (Finsupp.single a 1) :=
  ⟨monic_monomial_one, degree_X⟩

private lemma Head.mul {P Q : PolyR n r} (hP : Head i j P m) (hQ : Head i j Q q) :
    Head i j (P*Q) (m+q) :=
  ⟨hP.1.mul hQ.1, (degree_mul hP.1.ne_zero hQ.1.ne_zero).trans (congrArg₂ _ hP.2 hQ.2)⟩

private lemma Head.sub {P Q : PolyR n r} (hP : Head i j P m) (hQ : Head i j Q q)
    (h : q ≺[pairOrder i j] m) : Head i j (P-Q) m := by
  rw [← hP.2, ← hQ.2] at h
  exact ⟨(leadingCoeff_sub_of_lt h).trans hP.1, (degree_sub_of_lt h).trans hP.2⟩

private lemma Head.core (hij : i ≠ j) (u v : Fin r) (t : Option Bool) (ht : t = none → u < v) :
    Head i j (Chart.core i j u v t)
      (Finsupp.single (gVar u i) 1 + Finsupp.single (gVar v j) 1 + extra j t) := by
  have huv := (Head.var i j (gVar u i)).mul (Head.var i j (gVar v j))
  rcases t with _|(_|_)
  · have hlt := ht rfl
    rw [extra, add_zero]
    refine huv.sub ((Head.var i j (gVar v i)).mul (Head.var i j (gVar u j))) ?_
    apply pair_lt (gVar u i)
    · simp [gVar,hij,hlt.ne]
    intro s hs
    rcases key_g u hs with rfl|⟨b,hb,rfl⟩
    · simp [xVar,gVar]
    · simp [gVar,hij,hb.ne,(hb.trans hlt).ne]
  · refine huv.mul ((Head.var i j (yVar j)).sub (Head.var i j (yVar i)) ?_)
    apply pair_lt (yVar j)
    · simp [yVar,hij.symm]
    intro s hs
    rcases key_y hs with rfl|⟨b,rfl⟩ <;> simp [xVar,yVar,gVar]
  · refine huv.mul ((Head.var i j (xVar j)).sub (Head.var i j (xVar i)) ?_)
    exact pair_lt (xVar j) (by simp [xVar,hij.symm])
      (fun _ hs => (key_x hs).elim)

theorem HasLead.layer (hij : i ≠ j) (w : Fin n → Fin r) (u v : Fin r) (t : Option Bool)
    (ht : t = none → u < v) :
    HasLead i j 1 ((∑ k ∈ exterior i j, Finsupp.single (gVar (w k) k) 1) +
      Finsupp.single (gVar u i) 1 + Finsupp.single (gVar v j) 1 + extra j t) := by
  have h : Head i j (exteriorMon i j w) (∑ k ∈ exterior i j, Finsupp.single (gVar (w k) k) 1) := by
    constructor
    · exact MonomialOrder.Monic.prod fun k _ => (Head.var _ _ _).1
    · unfold exteriorMon
      rw [degree_prod (fun _ _ => X_ne_zero _)]
      simp only [degree_X]
  refine ⟨_, .layer w u v t, ?_⟩
  simpa only [Head, Chart.layer, add_assoc] using h.mul (Head.core hij u v t ht)

end IsoComm.Chart
