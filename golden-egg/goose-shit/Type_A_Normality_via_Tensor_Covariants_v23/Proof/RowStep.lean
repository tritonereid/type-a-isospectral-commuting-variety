import Proof.RowPath

/-!
# Polarization along the partial contraction

The alternating extension of the polarized derivative defines a
coefficient-linear map from each term to the next.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Equiv

variable {n r q d : ℕ} {u : Fin q → Fin r} {a b : Fin r} {P : PolyR n r}

theorem Form.coeff (c : Coeff n) (hp : Form d u P) : Form d u (c • P) where
  generated := (Row.generated n r d).smul_mem c hp.generated
  linear i := by rw [subst_smul, hp.linear, smul_add]
  alt i j hij := by rw [subst_smul, hp.alt i j hij, smul_neg]

lemma polar_add (a : Fin r) (P Q : PolyR n r) : polar a (P + Q) = polar a P + polar a Q := by
  simp only [polar, map_add, Polynomial.coeff_add]

lemma polar_smul (a : Fin r) (c : Coeff n) (P : PolyR n r) :
    polar a (c • P) = c • polar a P := by
  rw [polar_eq, polar_eq, subst_smul, map_smul]

lemma wedge_add (u : Fin q → Fin r) (z : Fin r) (P Q : PolyR n r) :
    wedge u z (P + Q) = wedge u z P + wedge u z Q := by
  simp only [wedge, map_add, Finset.sum_add_distrib]
  abel

lemma wedge_smul (u : Fin q → Fin r) (z : Fin r) (c : Coeff n) (P : PolyR n r) :
    wedge u z (c • P) = c • wedge u z P := by
  simp only [wedge, subst_smul, smul_sub, Finset.smul_sum]

namespace Contraction

variable (H : Contraction n) (s : ℂ) (f : Frame r q)

def polarized (P : PolyR n r) : PolyR n (r+1) :=
  subst (H.lifted s f) (polar f.a P) - H.c • subst (H.lifted s f) (polar f.b P)

def step (P : PolyR n r) : PolyR n (r+1) :=
  wedge (Fin.castSucc ∘ f.u) (Fin.last r) (H.polarized s f P)

lemma step_form (hp : Form d f.u P) : Form d (nextSlots f.u) (H.step s f P) := by
  have h := (H.lifted_form s f hp f.left).sub ((H.lifted_form s f hp f.right).coeff H.c)
  refine h.wedge ((Fin.castSucc_injective _).comp f.inj) (fun _ => Fin.castSucc_ne_last _) ?_
  rw [map_sub, subst_smul, H.lifted_last, H.lifted_last, smul_add]
  abel

lemma step_add (P Q : PolyR n r) :
    H.step s f (P + Q) = H.step s f P + H.step s f Q := by
  simp only [step, polarized, polar_add, map_add, smul_add, ← wedge_add]
  congr 1
  abel

lemma step_smul (c : Coeff n) (P : PolyR n r) :
    H.step s f (c • P) = c • H.step s f P := by
  simp only [step, polarized, polar_smul, subst_smul, ← wedge_smul, smul_sub,
    smul_comm c H.c]

def stepMap (d : ℕ) (hab : a ≠ b) (q : ℕ) :
    (products n d a b).K q →ₗ[Coeff n] (products n d a b).K (q+1) where
  toFun P := ⟨H.step s (frame hab q) P.val, by
    have h : Form d (nextSlots (frame hab q).u) (H.step s (frame hab q) P.val) :=
      H.step_form s _ ⟨P.property.1, P.property.2.1, P.property.2.2⟩
    change Form d (nextSlots (Fin.natAdd r : Fin q → Fin (r+q))) _ at h
    rw [next_natAdd] at h
    exact ⟨h.generated, h.linear, h.alt⟩⟩
  map_add' P Q := Subtype.ext (H.step_add s _ _ _)
  map_smul' c P := Subtype.ext (H.step_smul s _ _ _)

/-- The direction in the two base rows from a choice of auxiliary row. -/
def tangent (Z : Fin n → PolyR n r) : VarsR n r → PolyR n r :=
  oneRow f.a (fun j => includeCoeff r (H.U j) * Z j) -
    includeCoeff r H.c • oneRow f.b (fun j => includeCoeff r (H.U j) * Z j)

/-- The direction at an old alternating slot. -/
def slot (i : Fin q) : VarsR n r → PolyR n r :=
  oneRow (f.u i) (fun j => includeCoeff r (H.L j) * v (f.u i) j)

def velocity : VarsR n r → PolyR n r :=
  -(H.tangent f (rel f.a f.b) + ∑ i, H.slot f i)

lemma slot_sum (i : Fin r) (j : Fin n) :
    (∑ k, H.slot f k) (.inl (i,j)) =
      if i ∈ Finset.univ.image f.u then includeCoeff r (H.L j) * v i j else 0 := by
  rw [Finset.sum_apply]
  by_cases h : i ∈ Finset.univ.image f.u
  · rw [ite_eq_left h]
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    rw [Finset.sum_eq_single k]
    · simp [slot, oneRow, direction]
    · intro l _ hkl
      simp [slot, oneRow, direction, f.inj.ne hkl.symm]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : i ≠ f.u k := fun e => h (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [slot, oneRow, direction, hk]

@[simp] lemma velocity_eigen (z : Fin n ⊕ Fin n) : H.velocity f (.inr z) = 0 := by
  simp [velocity, tangent, Finset.sum_apply, slot, oneRow, direction]

@[simp] lemma include_C (c : ℂ) : includeCoeff r (C (σ := Fin n ⊕ Fin n) c) = C c := by
  rw [includeCoeff, rename_C]

lemma T_velocity (i : Fin r) (j : Fin n) :
    H.T s f i j = dilate H.D i j + C s * H.velocity f (.inl (i,j)) := by
  have ha : f.a ∉ Finset.univ.image f.u := by
    intro h
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
    exact f.left k hk
  have hb : f.b ∉ Finset.univ.image f.u := by
    intro h
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
    exact f.right k hk
  rw [velocity, Pi.neg_apply, Pi.add_apply, slot_sum]
  by_cases h : i = f.a
  · subst i
    simp [T, rows, dilate, tangent, f.ne, ha, oneRow, direction]
    ring
  by_cases k : i = f.b
  · subst i
    simp [T, rows, dilate, tangent, f.ne.symm, hb, oneRow, direction]
    ring
  by_cases hi : i ∈ Finset.univ.image f.u <;>
    simp [T, rows, dilate, tangent, W, h, k, hi, oneRow, direction, M]
  ring

lemma path_base :
    (fun z => base (dilate H.D) z + C s * H.velocity f z) = base (H.T s f) := by
  funext z
  rcases z with ⟨i,j⟩|z
  · exact (H.T_velocity s f i j).symm
  · simp [base]

def family (P : PolyR n r) := ray (base (dilate H.D)) (H.velocity f) P

lemma family_degree (hp : Generated d P) : (H.family f P).natDegree ≤ n*d := by
  let G : Rows n r r := fun i j => H.velocity f (.inl (i,j))
  have he : H.velocity f = direction G := by
    funext z
    rcases z with ⟨i,j⟩|z
    · rfl
    · exact H.velocity_eigen f z
  rw [family,he]
  exact ray_degree _ _ hp

lemma family_eval (P : PolyR n r) : (H.family f P).eval (C s) = subst (H.T s f) P := by
  rw [family, eval_ray, path_base]
  rfl

lemma family_zero (hp : Generated d P) : (H.family f P).eval 0 = H.D ^ (n*d) • P := by
  rw [family, eval_ray]
  simp only [zero_mul, add_zero]
  change subst (dilate H.D) P = _
  rw [dilate_generated _ hp, smul_eq, map_pow]

end Contraction
end IsoComm.Chart.Row
