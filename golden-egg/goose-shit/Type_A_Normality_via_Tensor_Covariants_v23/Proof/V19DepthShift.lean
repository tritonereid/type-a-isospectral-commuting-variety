import Proof.V19DepthTensor
import Proof.WordYReg

/-!
# Coordinates and triangular changes of variables

An involution replaces each chosen variable Xᵢ by wᵢ − Xᵢ. The only
hypothesis is that every wᵢ stays fixed, verified later by choice of
independent representatives.
-/

noncomputable section
namespace IsoComm.V19.Depth
open MvPolynomial RingTheory.Sequence
variable {σ R : Type*} [CommRing R]

theorem regular_vars [Fintype σ] (L : List σ) (hL : L.Nodup) :
    IsWeaklyRegular (MvPolynomial σ ℂ) (L.map (X (R:=ℂ))) := by
  let e := Fintype.equivFin σ
  have h := Chart.Word.regular_y (L.map e) (hL.map e.injective)
  have hr := regular_equiv (renameEquiv ℂ e.symm).toRingEquiv h
  simpa [List.map_map,Function.comp_def] using hr

variable [DecidableEq σ]

def flip (D : Finset σ) (w : σ → MvPolynomial σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => if i ∈ D then w i - X i else X i

@[simp] lemma flip_X (D : Finset σ) (w : σ → MvPolynomial σ R) (i : σ) :
    flip D w (X i) = if i ∈ D then w i - X i else X i := aeval_X _ _

@[simp] lemma flip_C (D : Finset σ) (w : σ → MvPolynomial σ R) (a : R) :
    flip D w (C a) = C a := (flip D w).commutes a

variable (D : Finset σ) (w : σ → MvPolynomial σ R) (hw : ∀ i ∈ D, flip D w (w i) = w i)

include hw in
lemma flip_involutive : Function.Involutive (flip D w) := by
  have he : (flip D w).comp (flip D w) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h : i ∈ D
    · simp [h,hw i h]
    · simp [h]
  exact fun x => DFunLike.congr_fun he x

def flipEquiv (hw : ∀ i ∈ D, flip D w (w i) = w i) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (flip D w) (flip D w)
    (AlgHom.ext (flip_involutive D w hw)) (AlgHom.ext (flip_involutive D w hw))

@[simp] lemma flipEquiv_apply (x : MvPolynomial σ R) :
    flipEquiv D w hw x = flip D w x := rfl

end IsoComm.V19.Depth
