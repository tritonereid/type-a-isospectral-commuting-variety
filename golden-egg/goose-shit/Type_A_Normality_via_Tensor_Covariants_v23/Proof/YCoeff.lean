import Proof.Generated

/-!
# Coefficients retaining a block of variables

Retain the variables indexed by an embedding, and fix the exponents on all
other variables. In particular `Chart.yCoeff` groups a polynomial by the
matrix and first-coordinate exponents, leaving polynomial coefficients in y.
-/

noncomputable section
namespace IsoComm
open MvPolynomial

namespace Project
open scoped Classical
variable {σ τ : Type*} [Finite σ] (e : τ ↪ σ)

def outside (m : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => if s ∈ Set.range e then 0 else m s

def inside (m : σ →₀ ℕ) : τ →₀ ℕ := m.comapDomain e e.injective.injOn

def join (m : σ →₀ ℕ) (a : τ →₀ ℕ) : σ →₀ ℕ := outside e m + a.embDomain e

@[simp] lemma outside_in (m : σ →₀ ℕ) (t : τ) : outside e m (e t) = 0 := by
  change (if e t ∈ Set.range e then 0 else m (e t)) = _
  simp

lemma outside_out (m : σ →₀ ℕ) {s : σ} (h : s ∉ Set.range e) : outside e m s = m s := by
  change (if s ∈ Set.range e then 0 else m s) = _
  simp [h]

omit [Finite σ] in
@[simp] lemma inside_apply (m : σ →₀ ℕ) (t : τ) : inside e m t = m (e t) := rfl

@[simp] lemma join_in (m : σ →₀ ℕ) (a : τ →₀ ℕ) (t : τ) :
    join e m a (e t) = a t := by
  simp [join]

lemma join_out (m : σ →₀ ℕ) (a : τ →₀ ℕ) {s : σ} (h : s ∉ Set.range e) :
    join e m a s = m s := by
  rw [join, _root_.add_apply, outside_out e m h, Finsupp.embDomain_of_notMem_range e a s h, add_zero]

lemma join_eq_iff (m : σ →₀ ℕ) (a : τ →₀ ℕ) (v : σ →₀ ℕ) :
    join e m a = v ↔ outside e m = outside e v ∧ a = inside e v := by
  constructor
  · rintro rfl
    constructor
    · ext s
      by_cases hs : s ∈ Set.range e
      · obtain ⟨t,rfl⟩ := hs; simp
      · rw [outside_out e m hs, outside_out e _ hs, join_out e _ _ hs]
    · ext t; simp
  · rintro ⟨ho,rfl⟩
    ext s
    by_cases hs : s ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hs; simp
    · rw [join_out e _ _ hs, ← outside_out e m hs, ho, outside_out e _ hs]

def substVar (s : σ) : MvPolynomial σ (MvPolynomial τ ℂ) :=
  if h : s ∈ Set.range e then C (X h.choose) else X s

def substPoly : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ (MvPolynomial τ ℂ) :=
  aeval (substVar e)

def block (m : σ →₀ ℕ) (P : MvPolynomial σ ℂ) : MvPolynomial τ ℂ :=
  (substPoly e P).coeff (outside e m)

omit [Finite σ] in
@[simp] lemma subst_in (t : τ) : substVar e (e t) = C (X t) := by
  have h : e t ∈ Set.range e := ⟨_,rfl⟩
  rw [substVar, dite_eq_left h, e.injective h.choose_spec]

omit [Finite σ] in
lemma subst_out {s : σ} (h : s ∉ Set.range e) : substVar e s = X s := by
  rw [substVar, dite_eq_right h]

theorem subst_monomial (m : σ →₀ ℕ) (a : ℂ) :
    substPoly e (monomial m a) = monomial (outside e m) (monomial (inside e m) a) := by
  induction m using Finsupp.induction₂ with
  | zero =>
    have ho : outside e 0 = 0 := by ext s; simp [outside]
    have hi : inside e 0 = 0 := by ext t; simp
    rw [ho, hi, ← C_apply, substPoly, aeval_C, algebraMap_apply, algebraMap_eq, C_apply, C_apply]
  | add_single s d m _ _ ih =>
    rw [monomial_add_single, map_mul, ih, map_pow, show substPoly e (X s) = _ from
      aeval_X (substVar e) s]
    by_cases hs : s ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hs
      have ho : outside e (m + Finsupp.single (e t) d) = outside e m := by
        ext u
        by_cases hu : u ∈ Set.range e
        · obtain ⟨v,rfl⟩ := hu; simp
        · have hne : u ≠ e t := fun he => hu ⟨_,he.symm⟩
          simp [outside_out e _ hu, hne]
      have hi : inside e (m + Finsupp.single (e t) d) = inside e m + Finsupp.single t d := by
        ext v; simp [Finsupp.single_apply]
      rw [ho, hi, subst_in, ← map_pow, mul_comm, C_mul_monomial, monomial_add_single,
        mul_comm (X t ^ d)]
    · have ho : outside e (m + Finsupp.single s d) = outside e m + Finsupp.single s d := by
        ext u
        by_cases hu : u ∈ Set.range e
        · obtain ⟨t,rfl⟩ := hu
          have hne : e t ≠ s := fun he => hs ⟨_,he⟩
          simp [hne]
        · rw [outside_out e _ hu, _root_.add_apply, _root_.add_apply, outside_out e _ hu]
      have hi : inside e (m + Finsupp.single s d) = inside e m := by
        ext t
        have hne : e t ≠ s := fun he => hs ⟨_,he⟩
        simp [hne]
      rw [ho, hi, subst_out e hs, monomial_add_single]

theorem coeff_block (m : σ →₀ ℕ) (P : MvPolynomial σ ℂ) (a : τ →₀ ℕ) :
    (block e m P).coeff a = P.coeff (join e m a) := by
  induction P using MvPolynomial.induction_on' with
  | monomial v c =>
    rw [block, subst_monomial, coeff_monomial, coeff_monomial]
    by_cases h : outside e m = outside e v
    · rw [ite_eq_left h, coeff_monomial]
      simp only [join_eq_iff, h, true_and]
    · rw [ite_eq_right h]
      simp [join_eq_iff, h]
  | add P Q hp hq =>
    unfold block at *
    simp only [map_add, AddMonoidAlgebra.coeff_add, _root_.add_apply, hp, hq]

end Project
namespace Chart

variable {n r : ℕ}

def yVar (i : Fin n) : VarsR n r := .inr (.inr i)

def yEmbedding (n r : ℕ) : Fin n ↪ VarsR n r :=
  ⟨yVar, fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

def withY (m : VarsR n r →₀ ℕ) (β : Fin n →₀ ℕ) :=
  Project.join (yEmbedding n r) m β

def yCoeff (m : VarsR n r →₀ ℕ) (P : PolyR n r) : MvPolynomial (Fin n) ℂ :=
  Project.block (yEmbedding n r) m P

theorem coeff_yCoeff (m : VarsR n r →₀ ℕ) (P : PolyR n r) (β : Fin n →₀ ℕ) :
    (yCoeff m P).coeff β = P.coeff (withY m β) :=
  Project.coeff_block _ _ _ _

@[simp] theorem withY_y (m : VarsR n r →₀ ℕ) (β : Fin n →₀ ℕ) (i : Fin n) :
    withY m β (.inr (.inr i)) = β i := Project.join_in (yEmbedding n r) m β i

@[simp] theorem withY_x (m : VarsR n r →₀ ℕ) (β : Fin n →₀ ℕ) (i : Fin n) :
    withY m β (.inr (.inl i)) = m (.inr (.inl i)) :=
  Project.join_out (yEmbedding n r) m β (by rintro ⟨k,h⟩; cases h)

@[simp] theorem withY_g (m : VarsR n r →₀ ℕ) (β : Fin n →₀ ℕ) (a : Fin r) (i : Fin n) :
    withY m β (.inl (a,i)) = m (.inl (a,i)) :=
  Project.join_out (yEmbedding n r) m β (by rintro ⟨k,h⟩; cases h)

end Chart
end IsoComm
