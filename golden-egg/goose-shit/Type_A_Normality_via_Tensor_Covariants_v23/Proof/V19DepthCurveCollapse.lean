import Proof.V19DepthCurveDiagonal

/-! # Specialization obtained by identifying selected primary coordinates -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open MvPolynomial
variable {n m : ℕ} (rep : Fin m → Fin m) (D : Finset (Fin m))

def root (i : Fin m) := if i ∈ D then rep i else i

lemma root_eq (hr : ∀ i ∈ D, rep i ∉ D) {i : Fin m} (hi : i ∈ D) :
    root rep D i = root rep D (rep i) := by simp [root,hi,hr i hi]

def closeX (n : ℕ) : R n m →ₐ[ℂ] R n m :=
  aeval (Sum.elim (Sum.elim (zx m) (zy m)) (Sum.elim (px n ∘ root rep D) (py n)))

def closeBoth (n : ℕ) : R n m →ₐ[ℂ] R n m :=
  aeval (Sum.elim (Sum.elim (zx m) (zy m))
    (Sum.elim (px n ∘ root rep D) (py n ∘ root rep D)))

@[simp] lemma closeX_zx (i : Fin n) : closeX rep D n (zx m i) = zx m i := aeval_X _ _
@[simp] lemma closeX_zy (i : Fin n) : closeX rep D n (zy m i) = zy m i := aeval_X _ _
@[simp] lemma closeX_px (n : ℕ) (i : Fin m) :
    closeX rep D n (px n i) = px n (root rep D i) := aeval_X _ _
@[simp] lemma closeX_py (n : ℕ) (i : Fin m) : closeX rep D n (py n i) = py n i := aeval_X _ _

@[simp] lemma closeBoth_zx (i : Fin n) : closeBoth rep D n (zx m i) = zx m i := aeval_X _ _
@[simp] lemma closeBoth_zy (i : Fin n) : closeBoth rep D n (zy m i) = zy m i := aeval_X _ _
@[simp] lemma closeBoth_px (n : ℕ) (i : Fin m) :
    closeBoth rep D n (px n i) = px n (root rep D i) := aeval_X _ _
@[simp] lemma closeBoth_py (n : ℕ) (i : Fin m) : closeBoth rep D n (py n i) = py n (root rep D i) := aeval_X _ _

lemma closeX_eval (n : ℕ) (i : Fin m) :
    closeX rep D n (evaluate n i) = evaluate n (root rep D i) := by
  simp only [evaluate,map_sum,map_mul,map_pow,closeX_px,closeX_py]

lemma closeX_param (p : R n m) :
    closeX rep D n (param n m p) = param n m (closeBoth rep D n p) := by
  have h : (closeX rep D n).comp (param n m) = (param n m).comp (closeBoth rep D n) := by
    apply MvPolynomial.algHom_ext
    rintro ((i|i)|(k|k))
    · change closeX rep D n (param n m (zx m i)) = param n m (closeBoth rep D n (zx m i))
      simp
    · change closeX rep D n (param n m (zy m i)) = param n m (closeBoth rep D n (zy m i))
      simp
    · change closeX rep D n (param n m (px n k)) = param n m (closeBoth rep D n (px n k))
      simp
    · change closeX rep D n (param n m (py n k)) = param n m (closeBoth rep D n (py n k))
      simp [closeX_eval]
  exact DFunLike.congr_fun h p

lemma closeBoth_swap (p : R n m) :
    closeBoth rep D n (swap n m p) = swap n m (closeBoth rep D n p) := by
  have h : (closeBoth rep D n).comp (swap n m).toAlgHom = (swap n m).toAlgHom.comp (closeBoth rep D n) := by
    apply MvPolynomial.algHom_ext
    rintro ((i|i)|(k|k))
    · change closeBoth rep D n (swap n m (zx m i)) = swap n m (closeBoth rep D n (zx m i))
      simp
    · change closeBoth rep D n (swap n m (zy m i)) = swap n m (closeBoth rep D n (zy m i))
      simp
    · change closeBoth rep D n (swap n m (px n k)) = swap n m (closeBoth rep D n (px n k))
      simp
    · change closeBoth rep D n (swap n m (py n k)) = swap n m (closeBoth rep D n (py n k))
      simp
  exact DFunLike.congr_fun h p

lemma factorX {A : Type*} [CommRing A] (φ : R n m →+* A)
    (h : ∀ i ∈ D, φ (dx n rep i) = 0) (p : R n m) :
    φ (closeX rep D n p) = φ p := by
  have he : φ.comp (closeX rep D n).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact congrArg φ ((closeX rep D n).commutes c)
    · rintro ((i|i)|(k|k))
      · exact congrArg φ (closeX_zx rep D i)
      · exact congrArg φ (closeX_zy rep D i)
      · change φ (closeX rep D n (px n k)) = φ (px n k)
        by_cases hk : k ∈ D
        · have hh := h k hk
          rw [dx,map_sub,sub_eq_zero] at hh
          simp [root,hk,hh]
        · simp [root,hk]
      · exact congrArg φ (closeX_py rep D n k)
  exact DFunLike.congr_fun he p

lemma factorBoth {A : Type*} [CommRing A] (φ : R n m →+* A)
    (h : ∀ i ∈ D, φ (dx n rep i) = 0) (g : ∀ i ∈ D, φ (dy n rep i) = 0) (p : R n m) :
    φ (closeBoth rep D n p) = φ p := by
  have he : φ.comp (closeBoth rep D n).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact congrArg φ ((closeBoth rep D n).commutes c)
    · rintro ((i|i)|(k|k))
      · exact congrArg φ (closeBoth_zx rep D i)
      · exact congrArg φ (closeBoth_zy rep D i)
      · change φ (closeBoth rep D n (px n k)) = φ (px n k)
        by_cases hk : k ∈ D
        · have hh := h k hk
          rw [dx,map_sub,sub_eq_zero] at hh
          simp [root,hk,hh]
        · simp [root,hk]
      · change φ (closeBoth rep D n (py n k)) = φ (py n k)
        by_cases hk : k ∈ D
        · have hh := g k hk
          rw [dy,map_sub,sub_eq_zero] at hh
          simp [root,hk,hh]
        · simp [root,hk]
  exact DFunLike.congr_fun he p

end IsoComm.V19.Hilb.Curve
