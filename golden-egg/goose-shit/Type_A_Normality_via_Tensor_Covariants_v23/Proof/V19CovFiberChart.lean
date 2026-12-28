import Proof.V19CovFiberTensor
import Proof.V19CovFiberAlt
import Proof.V19CovFiberInterp
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Dimension of the chart after fixing all z and all p-y coordinates
-/

noncomputable section
namespace IsoComm.V19.Hilb.Fiber
open MvPolynomial Cx
open scoped nonZeroDivisors TensorProduct
variable {n m : ℕ}
variable (k : Type*) [Field k] [Algebra ℂ k]
variable (S : Finset (Fin (count n m)))

abbrev Ext := k ⊗[ℂ] ↥(ordered n m S)

lemma chart_finite : Algebra.FiniteType (R n m) (ordered n m S) := by
  unfold ordered
  apply Algebra.FiniteType.adjoin_of_finite
  refine (Set.finite_range (fun z : Fin (count n m) × Box m =>
    ratio z.2 (index n m z.1))).subset ?_
  rintro x ⟨i,_,b,rfl⟩
  exact ⟨(i,b),rfl⟩

lemma chart_dim : IsNoetherianRing (Ext k S) ∧
    ringKrullDim (Ext k S) ≤ (↑(n+n+(m+m)) : WithBot ℕ∞) := by
  have : Algebra.FiniteType (R n m) (ordered n m S) := chart_finite S
  have hc : n+n+(m+m) = Nat.card (CoordIndex n m) := by simp [CoordIndex,Nat.card_eq_fintype_card]
  rw [hc]
  apply dim_tensor (ι := CoordIndex n m) (F := ℂ) (A := ↥(ordered n m S)) k
  intro x
  obtain ⟨d,p,_,hp⟩ := represented_of_mem x.property
  have hn := pow_ne_zero d (mt embed_zero.mp (den_ne n m S))
  refine ⟨den n m S ^ d,p,?_,?_⟩
  · apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    apply hn
    rw [← map_pow]
    exact congrArg Subtype.val h
  · apply Subtype.ext
    change embed n m (den n m S ^ d) * x.val = embed n m p
    rw [map_pow,← hp,mul_div_cancel₀ _ hn]

def poly : R n m →ₐ[ℂ] Ext k S :=
  Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom ℂ (R n m) (ordered n m S))

lemma poly_apply (a : R n m) : poly k S a = 1 ⊗ₜ[ℂ] algebraMap (R n m) (ordered n m S) a := rfl

abbrev BI (n m : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin m

def coord (i : BI n m) : R n m := bzMap n m (X i)

def viaBZ : BZ n m →ₐ[ℂ] ordered n m S :=
  IsScalarTower.toAlgHom ℂ (BZ n m) (ordered n m S)

lemma viaBZ_coord (i : BI n m) :
    scalarMap k (viaBZ S) (X i) = poly k S (coord i) := by
  rw [scalarMap_X,viaBZ,IsScalarTower.toAlgHom_apply,poly_apply,
    IsScalarTower.algebraMap_apply (BZ n m) (R n m) (ordered n m S)]
  rfl

variable [Algebra (R n m) k]

def eqn (p : R n m) : Ext k S :=
  poly k S p - algebraMap k (Ext k S) (algebraMap (R n m) k p)

def initial : Ideal (Ext k S) := cut ⊥ (fun i => eqn k S (coord i)) Finset.univ

lemma initial_dim [CharZero k] :
    ringKrullDim (Ext k S ⧸ initial k S) + (↑(n+n+m) : WithBot ℕ∞) ≤ ringKrullDim (Ext k S) := by
  have hv : (viaBZ S).Flat :=
    (RingHom.flat_algebraMap_iff.mpr (flat_ordered_z_all S))
  have h := flat_coord_dim (scalarMap k (viaBZ S)).toRingHom (scalarMap_flat k hv)
      (fun j => algebraMap (R n m) k (coord j)) Finset.univ
  have he (j : BI n m) :
      (scalarMap k (viaBZ S)).toRingHom (X j - C (algebraMap (R n m) k (coord j))) =
        eqn k S (coord j) := by
    change scalarMap k (viaBZ S) (X j - algebraMap k (MvPolynomial (BI n m) k) _) = _
    rw [map_sub,viaBZ_coord,AlgHom.commutes]
    rfl
  rw [funext he] at h
  simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_fin] at h
  exact h

end IsoComm.V19.Hilb.Fiber
