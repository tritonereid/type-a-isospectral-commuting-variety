import Proof.RowDegree
import Proof.GeneratedPair

/-!
# Specialization at an origin label

A pinned column has its matrix entries specialized to one coordinate vector
and both spectral coordinates set to zero. Column degree one identifies the
difference after deleting one entry with a single pinned coefficient.
-/

noncomputable section
namespace IsoComm.Chart

open MvPolynomial

variable {n r : ℕ}

def pinVar (k : Fin n) (t : Fin r) : VarsR n r → PolyR n r
  | .inl (i,j) => if j = k then (if i = t then 1 else 0) else X (.inl (i,j))
  | .inr (.inl j) => if j = k then 0 else X (.inr (.inl j))
  | .inr (.inr j) => if j = k then 0 else X (.inr (.inr j))

def pin (k : Fin n) (t : Fin r) : PolyR n r →ₐ[ℂ] PolyR n r := aeval (pinVar k t)

@[simp] theorem pin_X (k : Fin n) (t : Fin r) (s : VarsR n r) :
    pin k t (X s) = pinVar k t s := aeval_X _ _

namespace Row

def clearVar (s : VarsR n r) : PolyR n r →ₐ[ℂ] PolyR n r :=
  aeval fun z => if z = s then 0 else X z

@[simp] lemma clear_X (s z : VarsR n r) :
    clearVar s (X z) = if z = s then 0 else X z := aeval_X _ _

lemma clear_commute (s z : VarsR n r) (P : PolyR n r) :
    clearVar s (clearVar z P) = clearVar z (clearVar s P) := by
  have he : (clearVar s).comp (clearVar z) = (clearVar z).comp (clearVar s) := by
    apply MvPolynomial.algHom_ext
    intro u
    rw [AlgHom.comp_apply,AlgHom.comp_apply,clear_X,clear_X]
    by_cases hs : u = s <;> by_cases hz : u = z <;> simp only [hs,hz,ite_eq_left,map_zero] <;> split <;> simp_all
  exact DFunLike.congr_fun he P

@[simp] lemma clear_twice (s : VarsR n r) (P : PolyR n r) :
    clearVar s (clearVar s P) = clearVar s P := by
  have he : (clearVar s).comp (clearVar s) = clearVar s := by
    apply MvPolynomial.algHom_ext
    intro u
    by_cases hs : u = s <;> simp [hs]
  exact DFunLike.congr_fun he P

lemma clear_difference (s : VarsR n r) (P : PolyR n r) : X s ∣ P - clearVar s P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [show clearVar s (C c) = C c from (clearVar s).commutes c,sub_self];exact dvd_zero _
  | add _ _ h k => rw [map_add,add_sub_add_comm];exact dvd_add h k
  | mul_X P i h =>
    rw [map_mul,clear_X]
    by_cases hi : i = s
    · subst i; simp
    · rw [ite_eq_right hi,← sub_mul]; exact dvd_mul_of_dvd_left h _

abbrev entry (k : Fin n) (t : Fin r) : VarsR n r := .inl (t,k)
abbrev leftAxis (k : Fin n) : VarsR n r := .inr (.inl k)
abbrev rightAxis (k : Fin n) : VarsR n r := .inr (.inr k)

def basisVar (k : Fin n) (t : Fin r) : VarsR n r → PolyR n r
  | .inl (i,j) => if j = k then (if i = t then 1 else 0) else X (.inl (i,j))
  | .inr z => X (.inr z)

def basisColumn (k : Fin n) (t : Fin r) := aeval (R := ℂ) (basisVar k t)

lemma pin_eq (k : Fin n) (t : Fin r) (P : PolyR n r) :
    clearVar (rightAxis k) (clearVar (leftAxis k) (basisColumn k t P)) = pin k t P := by
  have he : (clearVar (rightAxis k)).comp
      ((clearVar (leftAxis k)).comp (basisColumn k t)) = pin k t := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|j|j) <;> by_cases h : j = k <;>
      simp [h,basisColumn,basisVar,pinVar,leftAxis,rightAxis]
  exact DFunLike.congr_fun he P

/-- Replace just one entry of a column by a multiple of itself. -/
def scaleEntry (k : Fin n) (t : Fin r) (z : PolyR n r) : PolyR n r →ₐ[ℂ] PolyR n r :=
  aeval fun a => if a = entry k t then z * X a else X a

@[simp] lemma scaleEntry_X (k : Fin n) (t : Fin r) (z : PolyR n r) (a : VarsR n r) :
    scaleEntry k t z (X a) = if a = entry k t then z * X a else X a := aeval_X _ _

lemma scaleEntry_one (k : Fin n) (t : Fin r) (P : PolyR n r) : scaleEntry k t 1 P = P := by
  have he : scaleEntry (n := n) k t 1 = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro a; simp
  exact DFunLike.congr_fun he P

private lemma monomial_column (k : Fin n) (t i : Fin r) (z : PolyR n r)
    (m : VarsR n r →₀ ℕ) (c : ℂ) (hm : ∀ a, m (.inl (a,k)) = if a = i then 1 else 0) :
    scaleEntry k t z (monomial m c) = clearVar (entry k t) (monomial m c) +
      z * v t k * basisColumn k t (monomial m c) := by
  let R := ∏ a ∈ Finset.univ.erase (entry k i), (X a : PolyR n r) ^ m a
  have he (F : VarsR n r → PolyR n r)
      (hf : ∀ j, (∀ a, j ≠ .inl (a,k)) → F j = X j) :
      aeval F (monomial m c) = C c * (F (entry k i) * R) := by
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (entry k i)),
      show m (entry k i) = 1 by rw [entry,hm,ite_eq_left rfl],pow_one,algebraMap_eq]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    by_cases h : ∀ a, j ≠ .inl (a,k)
    · rw [hf j h]
    push Not at h
    obtain ⟨a,rfl⟩ := h
    have ha : a ≠ i := fun e => (Finset.mem_erase.mp hj).1 (by rw [e])
    rw [hm,ite_eq_right ha,pow_zero,pow_zero]
  unfold scaleEntry clearVar basisColumn
  rw [he _ (fun j hj => ite_eq_right (hj t)),he _ (fun j hj => ite_eq_right (hj t)),
    he _ (by
      rintro (⟨a,b⟩|u) hj
      · exact ite_eq_right (show b ≠ k from fun h => hj a (by rw [h]))
      · rfl)]
  by_cases h : i = t
  · subst i; simp [entry,basisVar,v];ring
  simp [entry,basisVar,h]

lemma scaleEntry_formula {P : PolyR n r}
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1))
    (k : Fin n) (t : Fin r) (z : PolyR n r) :
    scaleEntry k t z P = clearVar (entry k t) P + z * v t k * basisColumn k t P := by
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hh := congrFun (hw (MvPolynomial.mem_support_iff.mp hm)) k
  rw [weight_apply] at hh
  obtain ⟨i,hi⟩ := choose_one hh
  exact monomial_column k t i z m _ hi

lemma entry_difference {P : PolyR n r}
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1))
    (k : Fin n) (t : Fin r) :
    P - clearVar (entry k t) P = v t k * basisColumn k t P := by
  have h := scaleEntry_formula hw k t 1
  rw [scaleEntry_one,one_mul,add_comm] at h
  exact sub_eq_iff_eq_add.mpr h

lemma scaleEntry_expand {P : PolyR n r}
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1))
    (k : Fin n) (t : Fin r) (z : PolyR n r) :
    scaleEntry k t z P = clearVar (entry k t) P + z * (P - clearVar (entry k t) P) := by
  rw [scaleEntry_formula hw,entry_difference hw,mul_assoc]

lemma pin_vanish {P : PolyR n r}
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1))
    {k : Fin n} {t : Fin r} (hp : pin k t P = 0) :
    clearVar (rightAxis k) (clearVar (leftAxis k) (P - clearVar (entry k t) P)) = 0 := by
  rw [entry_difference hw,map_mul,map_mul,pin_eq,hp,mul_zero]

end Row
end IsoComm.Chart
