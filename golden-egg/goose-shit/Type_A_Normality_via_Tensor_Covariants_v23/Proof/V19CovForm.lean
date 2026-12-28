import Proof.Fiber
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Orthogonal splitting in finite algebraic representations

We use a Hermitian pairing linear in the first variable. Only finite-dimensional
linear algebra is needed, including for restrictions of infinite-dimensional
actions to a finite collection of polynomial coefficients.
-/
noncomputable section
namespace IsoComm.V19
open Matrix
open scoped ComplexConjugate

structure Pairing (V : Type) [AddCommGroup V] [Module ℂ V] where
  form : V → V → ℂ
  add : ∀ x y z, form (x+y) z = form x z + form y z
  scale : ∀ c : ℂ, ∀ x y, form (c • x) y = c * form x y
  symm : ∀ x y, form x y = conj (form y x)
  nonneg : ∀ x, 0 ≤ (form x x).re
  pos : ∀ x, (form x x).re = 0 → x = 0

namespace Pairing
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
variable (B : Pairing V)
lemma zero (x : V) : B.form 0 x = 0 := by simpa using B.scale 0 x x
lemma right_zero (x : V) : B.form x 0 = 0 := by rw [B.symm,B.zero,map_zero]
lemma definite {x : V} (h : B.form x x = 0) : x = 0 :=
  B.pos x (by rw [h,Complex.zero_re])
lemma right_add (x y z : V) : B.form x (y+z) = B.form x y + B.form x z := by
  rw [B.symm,B.add,map_add,← B.symm,← B.symm]
lemma sub (x y z : V) : B.form (x-y) z = B.form x z - B.form y z := by
  rw [eq_sub_iff_add_eq,← B.add,sub_add_cancel]
lemma right_sub (x y z : V) : B.form x (y-z) = B.form x y - B.form x z := by
  rw [B.symm,B.sub,map_sub,← B.symm,← B.symm]
lemma right_scale (x y : V) (c : ℂ) : B.form x (c • y) = conj c * B.form x y := by
  rw [B.symm,B.scale,map_mul,← B.symm]

def prod (D : Pairing U) : Pairing (V × U) where
  form x y := B.form x.1 y.1 + D.form x.2 y.2
  add x y z := by simp only [Prod.fst_add,Prod.snd_add,B.add,D.add]; abel
  scale c x y := by simp only [Prod.smul_fst,Prod.smul_snd,B.scale,D.scale,mul_add]
  symm x y := by rw [map_add,← B.symm,← D.symm]
  nonneg x := by rw [Complex.add_re]; exact add_nonneg (B.nonneg _) (D.nonneg _)
  pos x h := by
    rw [Complex.add_re,add_eq_zero_iff_of_nonneg (B.nonneg _) (D.nonneg _)] at h
    exact Prod.ext (B.pos _ h.1) (D.pos _ h.2)

lemma residual_finite (s : Finset V) (x : V) :
    ∃ y : V, x - y ∈ Submodule.span ℂ (s : Set V) ∧
      ∀ z ∈ Submodule.span ℂ (s : Set V), B.form y z = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨x,by simp,?_⟩
    simp [B.right_zero]
  | @insert z s _ ih =>
    let W := Submodule.span ℂ (s : Set V)
    obtain ⟨y,hy,h⟩ := ih x
    obtain ⟨w,hw,k⟩ := ih z
    have e : B.form w z = B.form w w := sub_eq_zero.mp (by rw [← B.right_sub]; exact k _ hw)
    let c := B.form y z / B.form w z
    have ce : B.form y z = c * B.form w z := by
      by_cases he : B.form w z = 0
      · have h0 := B.definite (e ▸ he : B.form w w = 0)
        rw [he,mul_zero]
        exact h z (by simpa [h0] using hw)
      · exact (div_mul_cancel₀ _ he).symm
    rw [Finset.coe_insert]
    refine ⟨y - c • w, ?_, ?_⟩
    · apply Submodule.mem_span_insert.mpr
      refine ⟨c, (x-y) - c • (z-w), W.sub_mem hy (W.smul_mem _ hw), ?_⟩
      rw [smul_sub]
      abel
    · intro a ha
      obtain ⟨d,b,hb,rfl⟩ := Submodule.mem_span_insert.mp ha
      rw [B.right_add,B.right_scale,B.sub,B.sub,B.scale,B.scale,← ce,h b hb,k b hb]
      simp

variable [Module.Finite ℂ V]

lemma residual_exists (W : Submodule ℂ V) (x : V) :
    ∃ y : V, x - y ∈ W ∧ ∀ z ∈ W, B.form y z = 0 := by
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ W)
  rw [← hs]
  exact B.residual_finite s x

def residual (W : Submodule ℂ V) (x : V) : V := (B.residual_exists W x).choose

lemma delta (W : Submodule ℂ V) (x : V) : x - B.residual W x ∈ W :=
  (B.residual_exists W x).choose_spec.1

lemma orth (W : Submodule ℂ V) (x : V) : ∀ z ∈ W, B.form (B.residual W x) z = 0 :=
  (B.residual_exists W x).choose_spec.2

lemma unique (W : Submodule ℂ V) (x y : V) (h : x - y ∈ W)
    (ho : ∀ z ∈ W, B.form y z = 0) : B.residual W x = y := by
  have hd : B.residual W x - y ∈ W := by
    simpa using W.sub_mem h (B.delta W x)
  apply sub_eq_zero.mp
  apply B.definite
  rw [B.sub,B.orth _ _ _ hd,ho _ hd,sub_zero]

lemma residual_zero (W : Submodule ℂ V) {x : V} (hx : x ∈ W) : B.residual W x = 0 :=
  B.unique _ _ _ (by rwa [sub_zero]) fun z _ => B.zero z

def residualLin (W : Submodule ℂ V) : V →ₗ[ℂ] V where
  toFun := B.residual W
  map_add' x y := B.unique _ _ _
    (by rw [add_sub_add_comm]; exact W.add_mem (B.delta _ _) (B.delta _ _))
    (fun z hz => by rw [B.add,B.orth _ _ _ hz,B.orth _ _ _ hz,add_zero])
  map_smul' c x := B.unique _ _ _
    (by rw [RingHom.id_apply,← smul_sub]; exact W.smul_mem _ (B.delta _ _))
    (fun z hz => by rw [B.scale,B.orth _ _ _ hz,mul_zero])

lemma residual_nat (W : Submodule ℂ V) (f g : V →ₗ[ℂ] V)
    (hf : ∀ x ∈ W, f x ∈ W) (hg : ∀ x ∈ W, g x ∈ W)
    (hadj : ∀ x y, B.form (f x) y = B.form x (g y)) (x : V) :
    B.residual W (f x) = f (B.residual W x) :=
  B.unique _ _ _ (by rw [← map_sub]; exact hf _ (B.delta _ _))
    (fun z hz => by rw [hadj,B.orth _ _ _ (hg _ hz)])

end Pairing

section Matrix
variable {ι : Type} [Fintype ι]

lemma sqtrace (x : Matrix ι ι ℂ) :
    (x * xᴴ).trace.re = ∑ i, ∑ j, Complex.normSq (x i j) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    ← starRingEnd_apply,Complex.mul_conj,← Complex.ofRealHom_eq_coe,← map_sum]
  exact Complex.ofReal_re _

def matrixPairing (ι : Type) [Fintype ι] : Pairing (Matrix ι ι ℂ) where
  form x y := (x * yᴴ).trace
  add x y z := by rw [add_mul,trace_add]
  scale c x y := by rw [Matrix.smul_mul,trace_smul,smul_eq_mul]
  symm x y := by rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose]
  nonneg x := by
    rw [sqtrace]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
  pos x h := by
    rw [sqtrace] at h
    have h' (i : ι) := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (x i j)))).mp h
      i (Finset.mem_univ i)
    exact Matrix.ext fun i j => Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp
        (h' i) j (Finset.mem_univ j))

lemma matrix_adj (a x y : Matrix ι ι ℂ) :
    (matrixPairing ι).form (a*x) y = (matrixPairing ι).form x (aᴴ * y) := by
  change (a * x * yᴴ).trace = (x * (aᴴ * y)ᴴ).trace
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,trace_mul_cycle x]

lemma matrix_adj_right (a x y : Matrix ι ι ℂ) :
    (matrixPairing ι).form (x*a) y = (matrixPairing ι).form x (y * aᴴ) := by
  change (x * a * yᴴ).trace = (x * (y * aᴴ)ᴴ).trace
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

end Matrix
end IsoComm.V19
