import Proof.V19CovStrictRigidity
import Proof.V19CovFiber
import Mathlib.RingTheory.FiniteStability

/-!
# Function-field tangent bound on the noncyclic closed locus
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Matrix Module LinearMap Interpolation
open scoped Classical TensorProduct
variable {n m s : ℕ} {S : Finset (Fin (count n m))}
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

def labels (g : R n m →+* k) (c : ℂ) : List k :=
  List.ofFn fun i => g (Curve.primary n c i)

lemma frame_bound [CharZero L]
    (a : ↥S) (c : ℂ) (f : U S →+* L) (g : R n m →+* k)
    (hf : ∀ p, f (inc S p) = algebraMap k L (g p)) (he : f (tiltedRatio a c) = 0)
    (z : Fin s → L) (ds : Fin s → Derivation k L L)
    (hd : ∀ i j, ds i (z j) = if j = i then 1 else 0)
    (hz : ∀ D : Derivation k L L, (∀ r, D (f r) = 0) → ∀ i, D (z i) = 0) :
    s + (labels g c).toFinset.card + 1 ≤ m := by
  let P := fun i => inc S (Curve.primary n c i)
  let Q := fun i => inc S (py n i)
  have hp : Evaluates (mat a) (tiltedMat a c) P := eval_tilted a c
  have hq : Evaluates (mat a) (monMat a 0 1) Q := eval_y a
  have ht (i : Fin m) : algebraMap k L (g (Curve.primary n c i)) = f (P i) := (hf _).symm
  have hs : annih (act f (tiltedMat a c)) (labels g c) = 0 :=
    act_split f hp ht (Interpolation.injective a)
  have hY : SplitsOver k (act f (monMat a 0 1)) :=
    ⟨List.ofFn (fun i => g (py n i)),act_split f hq (fun i => (hf _).symm)
      (Interpolation.injective a)⟩
  have hxy := act_commute f hq hp (Interpolation.injective a)
  have hn : ∀ b ∈ labels g c, Nontrivial (eig (act f (tiltedMat a c)) b) :=
    act_eigen f hp ht (eval_unit a)
  have hr := tangent_bound hs hY hxy hn (cyclic a c f) (defective_of_zero a c f he)
    z ds hd (fun {D u} hu hx hy hv => hz D (fixed_chart a f c hu
      (fun p => by rw [hf,D.map_algebraMap]) hx hy hv))
  simpa only [finrank_pi,Fintype.card_fin] using hr

lemma tensor_fixed {A R : Type*} [CommRing A] [CommRing R] [Algebra R A] [Algebra R k]
    (φ : k ⊗[R] A →ₐ[k] L) (D : Derivation k L L) (h : ∀ a, D (φ (1 ⊗ₜ[R] a)) = 0) :
    ∀ x, D (φ x) = 0 := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | tmul b a =>
    have he : b ⊗ₜ[R] a = b • ((1 : k) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul]
    change D.toLinearMap (b • φ (1 ⊗ₜ[R] a)) = 0
    rw [map_smul,show D.toLinearMap (φ _) = 0 from h a,smul_zero]

variable (k) [Algebra (R n m) k] [CharZero k]

lemma component_dim (a : ↥S) (c : ℂ) {B : Type*} [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B]
    (π : k ⊗[R n m] U S →ₐ[k] B) (hs : Function.Surjective π)
    (he : π (1 ⊗ₜ[R n m] tiltedRatio a c) = 0) :
    ringKrullDim B + 1 ≤
      (↑(m - (labels (algebraMap (R n m) k) c).toFinset.card) : WithBot ℕ∞) := by
  let K := FractionRing B
  let φ : k ⊗[R n m] U S →ₐ[k] K := (IsScalarTower.toAlgHom k B K).comp π
  let f : U S →+* K := φ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hf (x : U S) : f x = φ (1 ⊗ₜ[R n m] x) := rfl
  have ht : f (tiltedRatio a c) = 0 := by
    rw [hf]
    unfold φ
    rw [AlgHom.comp_apply,he,map_zero]
  have hc (p : R n m) : f (inc S p) = algebraMap k K (algebraMap (R n m) k p) := by
    rw [hf,inc,← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact φ.commutes _
  obtain ⟨s,ds,z,hd,hz⟩ := parameters k B
  have hr (D : Derivation k K K) (h : ∀ x, D (f x) = 0) (i : Fin s) :
      D (algebraMap B K (z i)) = 0 := by
    obtain ⟨x,hx⟩ := hs (z i)
    rw [← hx]
    exact tensor_fixed φ D h x
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h := frame_bound a c f (algebraMap (R n m) k) hc ht
    (fun i => algebraMap B K (z i)) ds hz hr
  refine (add_le_add_left hd _).trans ?_
  rw [← Nat.cast_add_one]
  exact Nat.cast_le.mpr (by omega)

lemma cut_dim (a : ↥S) (c : ℂ) :
    ringKrullDim ((k ⊗[R n m] U S) ⧸ Ideal.span {(1 : k) ⊗ₜ[R n m] tiltedRatio a c}) + 1 ≤
      (↑(m - (labels (algebraMap (R n m) k) c).toFinset.card) : WithBot ℕ∞) := by
  have : Algebra.FiniteType (R n m) (U S) := Fiber.chart_finite S
  let I : Ideal (k ⊗[R n m] U S) := Ideal.span {(1 : k) ⊗ₜ[R n m] tiltedRatio a c}
  refine strict_of_components ((k ⊗[R n m] U S) ⧸ I) _ ?_
  intro Q hQ
  refine component_dim k a c ((Ideal.Quotient.mkₐ k Q).comp (Ideal.Quotient.mkₐ k I))
    ((Ideal.Quotient.mkₐ_surjective k Q).comp (Ideal.Quotient.mkₐ_surjective k I)) ?_
  rw [AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr
    (show (1 : k) ⊗ₜ[R n m] tiltedRatio a c ∈ I from Ideal.subset_span (Set.mem_singleton _)),
    map_zero]

end IsoComm.V19.Hilb.Strict
