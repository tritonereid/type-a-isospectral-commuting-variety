import Proof.RowProject

/-!
# Alternating projection on the auxiliary rows

Signed averaging over permutations of the auxiliary rows completes the
projection onto each term of the row complex. Both projections are linear
over the full polynomial ring of eigenvalues.
-/

noncomputable section
namespace IsoComm.Chart.Row

open Equiv MvPolynomial
variable {n r q d : ℕ}

/-- Extend a permutation by the identity on the original rows. -/
def relabel (r : ℕ) (σ : Perm (Fin q)) : Fin (r+q) → Fin (r+q) :=
  Fin.addCases (motive := fun _ => Fin (r+q)) (Fin.castAdd q)
    (fun i => Fin.natAdd r (σ i))

@[simp] theorem relabel_base (σ : Perm (Fin q)) (i : Fin r) :
    relabel r σ (i.castAdd q) = i.castAdd q := Fin.addCases_left _

@[simp] theorem relabel_aux (σ : Perm (Fin q)) (i : Fin q) :
    relabel r σ (Fin.natAdd r i) = Fin.natAdd r (σ i) := Fin.addCases_right _

def permRows (r : ℕ) (σ : Perm (Fin q)) : Rows n (r+q) (r+q) :=
  fun i j => v (relabel r σ i) j

def permute (r : ℕ) (σ : Perm (Fin q)) :
    PolyR n (r+q) →ₐ[ℂ] PolyR n (r+q) := subst (permRows r σ)

@[simp] theorem permute_v (σ : Perm (Fin q)) (i : Fin (r+q)) (j : Fin n) :
    permute r σ (v i j) = v (relabel r σ i) j := subst_v _ _ _

theorem permute_one (P : PolyR n (r+q)) : permute r (1 : Perm (Fin q)) P = P := by
  have he : permute r (1 : Perm (Fin q)) = AlgHom.id ℂ (PolyR n (r+q)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · change permute r (1 : Perm (Fin q)) (v i j) = v i j
      cases i using Fin.addCases <;> simp
    · exact subst_eig _ _
  rw [he]; rfl

theorem permute_mul (σ τ : Perm (Fin q)) (P : PolyR n (r+q)) :
    permute r (σ * τ) P = permute r σ (permute r τ P) := by
  have he : permute (n := n) r (σ * τ) = (permute r σ).comp (permute r τ) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · change permute r (σ * τ) (v i j) = permute r σ (permute r τ (v i j))
      cases i using Fin.addCases <;> simp
    · rw [AlgHom.comp_apply, permute, permute, permute, subst_eig, subst_eig, subst_eig]
  exact DFunLike.congr_fun he P

theorem permute_swap (i j : Fin q) : permute (n := n) r (swap i j) =
    subst (exchange (Fin.natAdd r i) (Fin.natAdd r j)) := by
  unfold permute
  congr 1
  funext a b
  cases a using Fin.addCases with
  | left a => simp [exchange, permRows, swap_apply_of_ne_of_ne (base_ne_aux a i) (base_ne_aux a j)]
  | right a => simp [exchange, permRows, (Fin.natAdd_injective q r).swap_apply i j a]

def permExpansion (n r : ℕ) (σ : Perm (Fin q)) : Expansion (permRows (n := n) r σ) Unit where
  index i _ := relabel r σ i
  a _ _ := 0
  b _ _ := 0
  c _ _ := 1
  gen _ _ := .one
  eq _ _ := by simp [permRows]

theorem permute_generated (σ : Perm (Fin q)) {P : PolyR n (r+q)} (hP : Generated d P) :
    Generated d (permute r σ P) := (permExpansion n r σ).generated hP

theorem permute_linear (σ : Perm (Fin q)) {P : PolyR n (r+q)}
    (hP : ∀ i : Fin q, subst (double (Fin.natAdd r i)) P = P + P) (i : Fin q) :
    subst (double (Fin.natAdd r i)) (permute r σ P) = permute r σ P + permute r σ P := by
  rw [← map_add, ← hP (σ⁻¹ i)]
  apply subst_swap
  intro a b
  cases a using Fin.addCases with
  | left a =>
    simp [permRows, double, base_ne_aux]
  | right a =>
    by_cases h : a = σ⁻¹ i
    · subst a; simp [permRows, double, map_ofNat]
    · have h' : σ a ≠ i := fun e => h (by rw [← e]; simp)
      have h'' : a ≠ σ.symm i := h
      simp [permRows, double, h'', (Fin.natAdd_injective q r).ne h']

/-- The signed action is coefficient-linear. -/
def signed (n r : ℕ) (σ : Perm (Fin q)) :
    PolyR n (r+q) →ₗ[Coeff n] PolyR n (r+q) :=
  if Perm.sign σ = 1 then linear (permRows r σ) else -linear (permRows r σ)

theorem signed_apply (σ : Perm (Fin q)) (P : PolyR n (r+q)) :
    signed n r σ P = if Perm.sign σ = 1 then permute r σ P else -permute r σ P := by
  unfold signed
  split <;> rfl

theorem signed_swap (i j : Fin q) (hij : i ≠ j) (σ : Perm (Fin q)) (P : PolyR n (r+q)) :
    signed n r (swap i j * σ) P =
      -subst (exchange (Fin.natAdd r i) (Fin.natAdd r j)) (signed n r σ P) := by
  rw [signed_apply, signed_apply, Perm.sign_mul, Perm.sign_swap hij, permute_mul,
    permute_swap]
  rcases Int.units_eq_one_or (Perm.sign σ) with hs|hs <;> simp [hs]

theorem signed_fixed {P : PolyR n (r+q)}
    (h : ∀ i j : Fin q, i ≠ j →
      subst (exchange (Fin.natAdd r i) (Fin.natAdd r j)) P = -P)
    (σ : Perm (Fin q)) : signed n r σ P = P := by
  induction σ using Perm.swap_induction_on with
  | one => simp [signed_apply, permute_one]
  | swap_mul σ i j hij ih => rw [signed_swap i j hij, ih, h i j hij, neg_neg]

def total (n r q : ℕ) : PolyR n (r+q) →ₗ[Coeff n] PolyR n (r+q) :=
  ∑ σ : Perm (Fin q), signed n r σ

theorem total_apply (P : PolyR n (r+q)) :
    total n r q P = ∑ σ : Perm (Fin q), signed n r σ P := by
  rw [total, LinearMap.sum_apply]

lemma total_exchange (i j : Fin q) (hij : i ≠ j) (P : PolyR n (r+q)) :
    subst (exchange (Fin.natAdd r i) (Fin.natAdd r j)) (total n r q P) = -total n r q P := by
  rw [total_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulLeft (swap i j)) _ _ fun σ => ?_
  change _ = -signed n r (swap i j * σ) P
  rw [signed_swap _ _ hij, neg_neg]

lemma total_linear {P : PolyR n (r+q)}
    (h : ∀ i : Fin q, subst (double (Fin.natAdd r i)) P = P + P) (i : Fin q) :
    subst (double (Fin.natAdd r i)) (total n r q P) = total n r q P + total n r q P := by
  rw [total_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [signed_apply]
  split
  · exact permute_linear σ h i
  · rw [map_neg, permute_linear σ h i, neg_add]

lemma total_generated {P : PolyR n (r+q)} (h : Generated d P) :
    Generated d (total n r q P) := by
  rw [total_apply]
  refine Generated.sum fun σ _ => ?_
  rw [signed_apply]
  split
  · exact permute_generated σ h
  · exact (permute_generated σ h).neg

/-- Reciprocal of the number of permutations, in the coefficient ring. -/
def factor (n q : ℕ) : Coeff n := C ((Fintype.card (Perm (Fin q)) : ℂ)⁻¹)

theorem factor_card (n q : ℕ) :
    factor n q * (Fintype.card (Perm (Fin q)) : Coeff n) = 1 := by
  rw [factor, ← map_natCast C, ← map_mul, inv_mul_cancel₀, map_one]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Coefficient-linear projection onto the alternating multilinear part. -/
def projector (n r q : ℕ) : PolyR n (r+q) →ₗ[Coeff n] PolyR n (r+q) :=
  factor n q • (total n r q).comp (project n r q)

theorem projector_mem (a b : Fin r) {P : PolyR n (r+q)} (hP : Generated d P) :
    projector n r q P ∈ (products n d a b).term q := by
  apply Submodule.smul_mem
  exact ⟨total_generated (project_generated hP), total_linear (project_linear P),
    fun i j hij => total_exchange i j hij _⟩

theorem projector_fixed {F : System n r} {P : PolyR n (r+q)} (hP : P ∈ F.term q) :
    projector n r q P = P := by
  obtain ⟨_,hl,ha⟩ := hP
  change factor n q • total n r q (project n r q P) = P
  rw [project_fixed hl, total_apply]
  simp_rw [signed_fixed ha]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (Coeff n), smul_smul,
    factor_card, one_smul]

/-- The row complex is termwise a retract of spaces of products of decorated
determinants on the enlarged set of colours. -/
def retraction (n d : ℕ) (a b : Fin r) (q : ℕ) :
    generated n (r+q) d →ₗ[Coeff n] (products n d a b).K q :=
  (projector n r q).restrict (fun _ hp => projector_mem a b hp)

def inclusion (n d : ℕ) (a b : Fin r) (q : ℕ) :
    (products n d a b).K q →ₗ[Coeff n] generated n (r+q) d :=
  Submodule.inclusion (fun _ hp => hp.1)

theorem retraction_inclusion (n d : ℕ) (a b : Fin r) (q : ℕ) :
    Function.LeftInverse (retraction n d a b q) (inclusion n d a b q) :=
  fun P => Subtype.ext (projector_fixed P.property)

end IsoComm.Chart.Row
