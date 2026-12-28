import Proof.V19CovPuncSupport
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Equality of geometric cycles by power sums

Complete equality of the trace functionals detects a tuple of points up
to permutation, with repetitions included.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Hilb.Frame MvPolynomial
open scoped Classical
variable {k L T ι : Type} [Field k] [Field L] [CommRing T] [Algebra k L]
    [Fintype ι] {m : ℕ}

def multiplicities (u : Fin m → ι) (i : ι) : ℕ := Fintype.card {j // u j = i}

omit [Fintype ι] in
lemma mult_pos (u : Fin m → ι) (hu : Function.Surjective u) (i : ι) :
    0 < multiplicities u i := by
  obtain ⟨j,hj⟩ := hu i
  exact Fintype.card_pos_iff.mpr ⟨⟨j,hj⟩⟩

lemma weight_sum (c : ι → Fin 2 → k) (u : Fin m → ι) (x : Plane L) :
    weights L c (multiplicities u) x = ∑ j, eval (values L (c (u j))) x := by
  rw [weights,← Equiv.sum_comp (Equiv.sigmaFiberEquiv u),Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : {j // u j = i}) : u (Equiv.sigmaFiberEquiv u ⟨i,j⟩) = i := j.property
  simp only [h,Finset.sum_const,Finset.card_univ,multiplicities]

lemma equal_sums [CharZero L] {A : Type} [CommRing A] [Algebra L A]
    (f g : Fin m → A →ₐ[L] L) (h : ∀ x, ∑ i, f i x = ∑ i, g i x) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, g (σ i) = f i := by
  let t := fun a : Fin m → A →ₐ[L] L => ∑ i, Finsupp.single (a i) (1 : L)
  have he : t f = t g := by
    apply linearIndependent_algHom_toLinearMap L A L
    simp only [t,map_sum,Finsupp.linearCombination_single,one_smul]
    exact LinearMap.ext fun x => by simpa only [LinearMap.sum_apply,AlgHom.toLinearMap_apply] using h x
  have hc (a : Fin m → A →ₐ[L] L) (b : A →ₐ[L] L) :
      t a b = (Fintype.card {i // a i = b} : L) := by
    simp [t,Finsupp.single_apply,Fintype.card_subtype,eq_comm]
  have eq (b : A →ₐ[L] L) : Fintype.card {i // f i = b} = Fintype.card {i // g i = b} :=
    Nat.cast_injective (R:=L) ((hc f b).symm.trans ((DFunLike.congr_fun he b).trans (hc g b)))
  let e := fun b => Fintype.equivOfCardEq (eq b)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

lemma equal_eval [CharZero L] (f g : Fin m → Fin 2 → L)
    (h : ∀ x : Plane L, ∑ i, eval (f i) x = ∑ i, eval (g i) x) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, g (σ i) = f i := by
  obtain ⟨σ,hσ⟩ := equal_sums (A:=Plane L) (fun i => aeval (f i)) (fun i => aeval (g i)) h
  refine ⟨σ,fun i => funext fun s => ?_⟩
  simpa only [aeval_X] using DFunLike.congr_fun (hσ i) (X s)

end IsoComm.V19.Hilb.Punctual
