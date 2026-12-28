import Proof.V19CxCube

/-!
# Input actions on the coefficient table

The input algebra is a second polynomial copy, with the common
eigenvalue coordinates. On the summand corresponding to σ, qⱼ acts
by p_{σ(j)}. Acting on input indices by τ sends σ to σ τ⁻¹.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

def rawS (n : ℕ) (τ : Orderings m) : Module.End (TestPoly n m) (Raw n m) where
  toFun F σ := F (σ * τ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def qPoly (σ : Orderings m) : TestPoly n m →ₐ[ℂ] TestPoly n m :=
  ev (Sum.inr ∘ σ)

def rawQ (H : TestPoly n m) : Module.End (TestPoly n m) (Raw n m) where
  toFun F σ := qPoly σ H * F σ
  map_add' F G := by funext σ; simp [mul_add]
  map_smul' a F := by funext σ; simp [mul_left_comm]

@[simp] lemma rawS_apply (τ : Orderings m) (F : Raw n m) (σ : Orderings m) :
    rawS n τ F σ = F (σ * τ) := rfl

@[simp] lemma rawQ_apply (H : TestPoly n m) (F : Raw n m) (σ : Orderings m) :
    rawQ H F σ = qPoly σ H * F σ := rfl

@[simp] lemma ev_qPoly (c : Labels n m) (σ : Orderings m) (H : TestPoly n m) :
    ev c (qPoly σ H) = ev (c ∘ σ) H := ev_ev _ _ _

lemma qPoly_mul (σ τ : Orderings m) (H : TestPoly n m) :
    qPoly (σ * τ) H = qPoly σ (qPoly τ H) := (ev_qPoly (Sum.inr ∘ σ) τ H).symm

lemma entry_rawS (c t : Labels n m) (τ : Orderings m) (F : Raw n m) :
    entry c t (rawS n τ F) = entry c (t ∘ τ) F := by
  unfold entry
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : (t = c ∘ σ) ↔ (t ∘ τ = c ∘ ⇑(Equiv.mulRight τ σ)) :=
    τ.surjective.injective_comp_right.eq_iff.symm
  simp only [e,rawS_apply]
  rfl

lemma entry_rawQ (c t : Labels n m) (H : TestPoly n m) (F : Raw n m) :
    entry c t (rawQ H F) = ev t H * entry c t F := by
  simp only [entry, rawQ_apply, map_mul, ev_qPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split <;> simp_all

def actS (n : ℕ) (D : Finset (Fin m)) (τ : Orderings m) :
    Module.End (TestPoly n m) (Face n D) :=
  (rel n D).mapQ (rel n D) (rawS n τ) (by
    intro F hF c hc t
    rw [entry_rawS, mem_rel.mp hF _ hc])

def actQ (D : Finset (Fin m)) (H : TestPoly n m) : Module.End (TestPoly n m) (Face n D) :=
  (rel n D).mapQ (rel n D) (rawQ H) (by
    intro F hF c hc t
    rw [entry_rawQ, mem_rel.mp hF _ hc, mul_zero])

@[simp] lemma actS_pack (τ : Orderings m) (F : Raw n m) :
    actS n D τ (pack n D F) = pack n D (rawS n τ F) := rfl

@[simp] lemma actQ_pack (H : TestPoly n m) (F : Raw n m) :
    actQ D H (pack n D F) = pack n D (rawQ H F) := rfl

@[simp] theorem actS_one (x : Face n D) : actS n D 1 x = x := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  rw [actS_pack]
  rfl

theorem actS_mul (τ π : Orderings m) (x : Face n D) :
    actS n D (τ * π) x = actS n D τ (actS n D π x) := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  simp only [actS_pack]
  rfl

def inputPerm (n : ℕ) (D : Finset (Fin m)) :
    Orderings m →* Module.End (TestPoly n m) (Face n D) where
  toFun := actS n D
  map_one' := LinearMap.ext actS_one
  map_mul' τ π := LinearMap.ext (actS_mul τ π)

@[simp] theorem actQ_one (x : Face n D) : actQ D (1 : TestPoly n m) x = x := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  simp only [actQ_pack]
  congr 1
  funext σ
  simp

theorem actQ_mul (H G : TestPoly n m) (x : Face n D) :
    actQ D (H * G) x = actQ D H (actQ D G x) := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  simp only [actQ_pack]
  congr 1
  funext σ
  simp [mul_assoc]

theorem actQ_add (H G : TestPoly n m) (x : Face n D) :
    actQ D (H + G) x = actQ D H x + actQ D G x := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  simp only [actQ_pack, ← map_add]
  congr 1
  funext σ
  simp [add_mul]

@[simp] theorem actQ_zero (x : Face n D) : actQ D (0 : TestPoly n m) x = 0 := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  rw [actQ_pack, show rawQ (0 : TestPoly n m) F = 0 by funext σ; simp, map_zero]

def inputPoly (n : ℕ) (D : Finset (Fin m)) :
    TestPoly n m →+* Module.End (TestPoly n m) (Face n D) where
  toFun := actQ D
  map_one' := LinearMap.ext actQ_one
  map_mul' H G := LinearMap.ext (actQ_mul H G)
  map_zero' := LinearMap.ext actQ_zero
  map_add' H G := LinearMap.ext (actQ_add H G)
theorem actS_actQ (τ : Orderings m) (H : TestPoly n m) (x : Face n D) :
    actS n D τ (actQ D H x) = actQ D (qPoly τ H) (actS n D τ x) := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  simp only [actQ_pack, actS_pack]
  congr 1
  funext σ
  simp [qPoly_mul]

lemma faceMap_actS (h : D ⊆ E) (τ : Orderings m) (x : Face n D) :
    faceMap n h (actS n D τ x) = actS n E τ (faceMap n h x) := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  rfl

lemma faceMap_actQ (h : D ⊆ E) (H : TestPoly n m) (x : Face n D) :
    faceMap n h (actQ D H x) = actQ E H (faceMap n h x) := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  rfl

lemma rawS_single (τ σ : Orderings m) (f : TestPoly n m) :
    rawS n τ (Pi.single σ f) = Pi.single (σ * τ⁻¹) f := by
  funext π
  simp only [rawS_apply, Pi.single_apply, eq_mul_inv_iff_mul_eq]

lemma rawQ_single (H : TestPoly n m) (σ : Orderings m) (f : TestPoly n m) :
    rawQ H (Pi.single σ f) = Pi.single σ (qPoly σ H * f) := by
  funext π
  by_cases h : π = σ <;> simp [h]

end IsoComm.V19.Cx
