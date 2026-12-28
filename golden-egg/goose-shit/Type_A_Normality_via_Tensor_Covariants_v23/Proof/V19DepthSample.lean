import Proof.V19DepthMarker
import Proof.V19DepthAltPower

/-! # Simultaneous evaluation of decorated determinants on permutation matrices -/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open MvPolynomial Chart Chart.Row Cx Coloring Equiv
open scoped Classical
variable {n m : ℕ}

def idSample (n m : ℕ) : PolyR m m →ₐ[ℂ] R n m :=
  aeval (Sum.elim (fun ij => if ij.1 = ij.2 then 1 else 0) (Sum.elim (px n) (py n)))

def sample (n : ℕ) (σ : Orderings m) : PolyR m m →ₐ[ℂ] R n m :=
  (qPoly σ).comp ((idSample n m).comp (permuteCols σ⁻¹))

@[simp] lemma sample_x (n : ℕ) (σ : Orderings m) (j : Fin m) :
    sample n σ (Row.x j) = px n j := by
  simp [sample,Row.x,permuteColsVar,idSample]

@[simp] lemma sample_y (n : ℕ) (σ : Orderings m) (j : Fin m) :
    sample n σ (Row.y j) = py n j := by
  simp [sample,Row.y,permuteColsVar,idSample]

@[simp] lemma sample_diag (n : ℕ) (σ : Orderings m) (j : Fin m) :
    sample n σ (v j j) = if σ j = j then 1 else 0 := by
  simp [sample,v,permuteColsVar,idSample,Equiv.eq_symm_apply]

lemma sample_det (n : ℕ) (σ : Orderings m) (rows : Fin m → Fin m) (a b : Fin m → ℕ) :
    sample n σ (detTerm rows a b) = ((Perm.sign σ : ℤ) : R n m) *
      qPoly σ (idSample n m (detTerm rows a b)) := by
  simp [sample,permuteCols_det]

lemma sample_alt (n : ℕ) (σ : Orderings m) (b : Box m) :
    sample n σ (alt b) = delta n b := by
  rw [alt,Alternant.minor,delta_minor,Alternant.minor]
  simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,sample_x,sample_y] using
    Alternant.map_det (sample n σ).toRingHom Row.x Row.y
      (fun i => (b i).1.val) (fun i => (b i).2.val)

lemma sample_mark (n : ℕ) (σ : Orderings m) (b : Box m) :
    sample n σ (mark b) = if σ = 1 then delta n b else 0 := by
  rw [mark,map_mul,sample_alt,map_prod]
  by_cases h : σ = 1
  · simp [h]
  · have he : ∃ j, σ j ≠ j := by
      by_contra! hz
      exact h (Equiv.ext hz)
    obtain ⟨j,hj⟩ := he
    rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ j) (by rw [sample_diag,ite_eq_right hj]),
      mul_zero]

lemma sample_scalar {P : PolyR m m} (hp : Generated 0 P) (σ τ : Orderings m) :
    sample n σ P = sample n τ P := by
  refine Generated.zero_induction (motive:=fun Q => sample n σ Q = sample n τ Q) hp
    (fun c => ?_) (fun _ _ h g => ?_) (fun _ i h => ?_) (fun _ i h => ?_)
  · exact ((sample n σ).commutes c).trans ((sample n τ).commutes c).symm
  · rw [map_add,map_add,h,g]
  · change sample n σ (_ * Row.x i) = sample n τ (_ * Row.x i)
    rw [map_mul,map_mul,h,sample_x,sample_x]
  · change sample n σ (_ * Row.y i) = sample n τ (_ * Row.y i)
    rw [map_mul,map_mul,h,sample_y,sample_y]

theorem sample_expand (n : ℕ) {P : PolyR m m} (h : Based ∅ P) :
    ∃ (ι : Type) (_ : Fintype ι) (u v : ι → R n m), ∀ σ : Orderings m,
      ∑ j, u j * (((Perm.sign σ : ℤ) : R n m) * qPoly σ (v j)) = sample n σ P := by
  induction h with
  | zero => exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun _ => by simp⟩
  | add _ _ hp hq =>
    obtain ⟨ι,hι,u,v,he⟩ := hp
    obtain ⟨κ,hκ,w,z,hf⟩ := hq
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim u w,Sum.elim v z,fun σ => ?_⟩
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,he,hf,map_add]
  | smul c hc _ h =>
    obtain ⟨ι,hι,u,v,he⟩ := h
    refine ⟨ι,hι,fun j => sample n 1 c * u j,v,fun σ => ?_⟩
    simp only [mul_assoc,← Finset.mul_sum,he,map_mul,sample_scalar hc (1 : Orderings m) σ]
  | det rows a b _ =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => idSample n m (detTerm rows a b),fun σ => ?_⟩
    simp [sample_det]

structure Separator (n : ℕ) (b : Box m) where
  ι : Type
  [finite : Fintype ι]
  left : ι → R n m
  right : ι → R n m
  formula : ∀ σ : Orderings m,
    ∑ j, left j * (((Perm.sign σ : ℤ) : R n m) * qPoly σ (right j)) =
      if σ = 1 then delta n b else 0

attribute [instance] Separator.finite

theorem separator_exists (n : ℕ) (b : Box m) : Nonempty (Separator n b) := by
  obtain ⟨ι,hι,u,v,he⟩ := sample_expand n (based_empty_iff.mpr (mark_generated b))
  exact ⟨⟨ι,u,v,fun σ => (he σ).trans (sample_mark n σ b)⟩⟩

def sep (n : ℕ) (b : Box m) : Separator n b := Classical.choice (separator_exists n b)

end IsoComm.V19.Hilb.Procesi
