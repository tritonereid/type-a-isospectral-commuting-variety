import Proof.Fiber

/-!
# The reduced union of one-output graphs

For each ordered point choose a polynomial in all the parameters. If the values
at two labels agree when the points coincide, they are restrictions of a single
polynomial in the ordered parameters and one extra point. The constructive
proof subtracts the polynomial obtained by replacing one parameter with the
extra point. No division is needed, including at multiple collisions.
-/

noncomputable section
namespace IsoComm.Diag
variable {n : ℕ}

/-- Polynomials in the ordered eigenvalues, viewed as actual functions. -/
inductive Base : (Param n → ℂ) → Prop
  | const (z : ℂ) : Base (fun _ => z)
  | first (i : Fin n) : Base (fun p => p.2.1 i)
  | second (i : Fin n) : Base (fun p => p.2.2 i)
  | add {f g : Param n → ℂ} : Base f → Base g → Base (fun p => f p + g p)
  | mul {f g : Param n → ℂ} : Base f → Base g → Base (fun p => f p * g p)

theorem Base.sub {f g : Param n → ℂ} (hf : Base f) (hg : Base g) :
    Base (fun p => f p - g p) := by
  simpa only [neg_mul, one_mul, sub_eq_add_neg] using hf.add ((Base.const (-1)).mul hg)

theorem Base.lift {f : Param n → ℂ} (hf : Base f) :
    ∃ a : Coord n, (∀ g, actCoord g a = a) ∧ ∀ p : Param n, a.val (1,p.2) = f p := by
  induction hf with
  | const c => exact ⟨algebraMap ℂ (Coord n) c, fun g => (actCoord g).commutes _, fun _ => rfl⟩
  | first i => exact ⟨eigA i, fun g => rfl, fun _ => rfl⟩
  | second i => exact ⟨eigB i, fun g => rfl, fun _ => rfl⟩
  | @add f g _ _ h₁ h₂ =>
    obtain ⟨a,ha,ea⟩ := h₁
    obtain ⟨b,hb,eb⟩ := h₂
    refine ⟨a+b, fun u => by rw [map_add, ha, hb], fun p => ?_⟩
    change a.val (1,p.2) + b.val (1,p.2) = f p + g p
    rw [ea, eb]
  | @mul f g _ _ h₁ h₂ =>
    obtain ⟨a,ha,ea⟩ := h₁
    obtain ⟨b,hb,eb⟩ := h₂
    refine ⟨a*b, fun u => by rw [map_mul, ha, hb], fun p => ?_⟩
    change a.val (1,p.2) * b.val (1,p.2) = f p * g p
    rw [ea, eb]

private theorem base_polynomial (P : Poly n) :
    Base (fun p : Param n => value p (MvPolynomial.aeval (R := ℂ) diagonalVar P)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, AlgHom.commutes]
    exact Base.const _
  | add _ _ hQ hR => simp only [map_add]; exact hQ.add hR
  | mul_X _ s hQ =>
    simp only [map_mul, MvPolynomial.aeval_X]
    apply hQ.mul
    rcases s with ⟨i,j⟩ | (i | i)
    · exact Base.const _
    · exact Base.first i
    · exact Base.second i

theorem base_specialization (z : Norm n) : Base (n := n) (fun p : Param n => atPoint p z) := by
  simp only [atPoint, specialize, AlgHom.comp_apply]
  exact base_polynomial (normEmbed n z)

/-- Restrictions of polynomials in one output and the ordered points. -/
inductive Graph : (Param n → Fin n → ℂ) → Prop
  | base {f : Param n → ℂ} : Base f → Graph (fun p _ => f p)
  | first : Graph (fun p i => p.2.1 i)
  | second : Graph (fun p i => p.2.2 i)
  | add {F G : Param n → Fin n → ℂ} :
      Graph F → Graph G → Graph (fun p i => F p i + G p i)
  | mul {F G : Param n → Fin n → ℂ} :
      Graph F → Graph G → Graph (fun p i => F p i * G p i)

variable {H F : Param n → Fin n → ℂ}

theorem Graph.sub (hH : Graph H) (hF : Graph F) : Graph (fun p i => H p i - F p i) := by
  simpa only [neg_mul, one_mul, sub_eq_add_neg] using hH.add ((Graph.base (.const (-1))).mul hF)

theorem Graph.atLabel (hH : Graph H) (i : Fin n) : Base (fun p => H p i) := by
  induction hH with
  | base hf => exact hf
  | first => exact Base.first _
  | second => exact Base.second _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

/-- Compatibility condition along the pairwise intersections of graphs. -/
def Compatible (F : Param n → Fin n → ℂ) : Prop :=
  ∀ (p : Param n) (i j : Fin n), p.2.1 i = p.2.1 j → p.2.2 i = p.2.2 j → F p i = F p j

theorem Graph.compatible (hH : Graph H) : Compatible H := by
  intro p i j ha hb
  induction hH with
  | base _ => rfl
  | first => exact ha
  | second => exact hb
  | add _ _ h₁ h₂ => exact congrArg₂ (· + ·) h₁ h₂
  | mul _ _ h₁ h₂ => exact congrArg₂ (· * ·) h₁ h₂

/-- Set the parameter at `i` to the value of the output `j`. -/
def replaceAt (p : Param n) (i j : Fin n) : Param n :=
  (p.1, Function.update p.2.1 i (p.2.1 j), Function.update p.2.2 i (p.2.2 j))

theorem replace_self (p : Param n) (i : Fin n) : replaceAt p i i = p := by
  simp [replaceAt]

theorem replace_left (p : Param n) (i j : Fin n) :
    (replaceAt p i j).2.1 i = p.2.1 j ∧ (replaceAt p i j).2.2 i = p.2.2 j := by
  simp [replaceAt]

theorem replace_right (p : Param n) (i j : Fin n) :
    (replaceAt p i j).2.1 j = p.2.1 j ∧ (replaceAt p i j).2.2 j = p.2.2 j := by
  by_cases h : j = i
  · subst j; rw [replace_self]; exact ⟨rfl,rfl⟩
  · simp [replaceAt, h]

theorem Base.replace {f : Param n → ℂ} (hf : Base f) (i : Fin n) :
    Graph (fun p j => f (replaceAt p i j)) := by
  induction hf with
  | const c => exact Graph.base (.const _)
  | first a =>
    by_cases h : a = i
    · subst a; simpa only [fun p j => (replace_left p i j).1] using
        (Graph.first (n := n))
    · simpa only [replaceAt, Function.update_of_ne h] using (Graph.base (.first a))
  | second a =>
    by_cases h : a = i
    · subst a; simpa only [fun p j => (replace_left p i j).2] using
        (Graph.second (n := n))
    · simpa only [replaceAt, Function.update_of_ne h] using (Graph.base (.second a))
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

theorem Graph.replace (hH : Graph H) (i : Fin n) :
    Graph (fun p j => H (replaceAt p i j) j) := by
  induction hH with
  | base hf => exact hf.replace i
  | first =>
    simp only [fun p j => (replace_right p i j).1]
    exact Graph.first
  | second =>
    simp only [fun p j => (replace_right p i j).2]
    exact Graph.second
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

/-- A correction term vanishing at all labels already handled. -/
private theorem correction (s : Finset (Fin n)) (j : Fin n)
    {f : Param n → ℂ} (hf : Base f)
    (hv : ∀ i ∈ s, ∀ p : Param n, p.2.1 i = p.2.1 j → p.2.2 i = p.2.2 j → f p = 0) :
    ∃ G : Param n → Fin n → ℂ, Graph G ∧
      (∀ i ∈ s, ∀ p, G p i = 0) ∧ ∀ p, G p j = f p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Graph.base hf, by simp, fun _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨G,hG,hz,he⟩ := ih fun a ha => hv a (Finset.mem_insert_of_mem ha)
    refine ⟨_, hG.sub (hG.replace i), ?_, ?_⟩
    · intro a ha p
      rcases Finset.mem_insert.mp ha with rfl | h
      · rw [replace_self, sub_self]
      · rw [hz a h, hz a h, sub_self]
    · intro p
      have h := hv i (Finset.mem_insert_self ..) (replaceAt p i j)
        ((replace_left p i j).1.trans (replace_right p i j).1.symm)
        ((replace_left p i j).2.trans (replace_right p i j).2.symm)
      rw [he, he, h, sub_zero]

/-- Pairwise compatibility is sufficient for one-output interpolation. -/
theorem interpolate (hF : ∀ i : Fin n, Base (fun p => F p i)) (hc : Compatible F) :
    Graph F := by
  have haux (s : Finset (Fin n)) :
      ∃ H : Param n → Fin n → ℂ, Graph H ∧ ∀ i ∈ s, ∀ p, H p i = F p i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, Graph.base (.const 0), by simp⟩
    | @insert j s hj ih =>
      obtain ⟨H,hH,he⟩ := ih
      obtain ⟨G,hG,hz,hg⟩ := correction s j ((hF j).sub (hH.atLabel j)) (by
        intro i hi p ha hb
        rw [← hc p i j ha hb, ← hH.compatible p i j ha hb, he i hi, sub_self])
      refine ⟨_, hH.add hG, fun i hi p => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | h
      · rw [hg, add_sub_cancel]
      · rw [he i h, hz i h, add_zero]
  obtain ⟨H,hH,he⟩ := haux Finset.univ
  have : H = F := funext fun p => funext fun i => he i (Finset.mem_univ _) p
  exact this ▸ hH

/-- Monomial presentation, for applying the matching differential. -/
inductive Terms : (Param n → Fin n → ℂ) → Prop
  | term {f : Param n → ℂ} (hf : Base f) (a b : ℕ) :
      Terms (fun p i => (p.2.1 i ^ a * p.2.2 i ^ b) * f p)
  | add {F G : Param n → Fin n → ℂ} :
      Terms F → Terms G → Terms (fun p i => F p i + G p i)

theorem Terms.mul (hH : Terms H) (hF : Terms F) : Terms (fun p i => H p i * F p i) := by
  induction hH with
  | add _ _ ha hb => simp only [add_mul]; exact ha.add hb
  | @term f hf a b =>
    induction hF with
    | add _ _ ha hb => simp only [mul_add]; exact ha.add hb
    | @term g hg c d =>
      have e (p : Param n) (i : Fin n) :
          (p.2.1 i ^ a * p.2.2 i ^ b * f p) * (p.2.1 i ^ c * p.2.2 i ^ d * g p) =
          p.2.1 i ^ (a+c) * p.2.2 i ^ (b+d) * (f p * g p) := by
        rw [mul_mul_mul_comm, pow_add, pow_add, mul_mul_mul_comm (p.2.1 i ^ a)]
      simp only [e]
      exact Terms.term (hf.mul hg) _ _

theorem Graph.terms (hH : Graph H) : Terms H := by
  induction hH with
  | base hf => simpa using Terms.term hf 0 0
  | first => simpa using Terms.term (Base.const (n := n) 1) 1 0
  | second => simpa using Terms.term (Base.const (n := n) 1) 0 1
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

end IsoComm.Diag
