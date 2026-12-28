import Proof.V19DepthAll51
import Proof.V19DepthLocalBasis

/-! # Orderings as independent coordinates for source and target -/

noncomputable section
namespace IsoComm.V19.Hilb.Compare
open Cx CategoryTheory CategoryTheory.Limits DerivedCategory Hyper Incidence
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

abbrev V (n m : ℕ) := (Orderings m → unionIdeal n m)

def cglobal (n m : ℕ) : V n m ≃ₗ[R n m] H (C n m) 0 :=
  (covH0 n m).trans (zeroIso (C n m)).symm.toLinearEquiv

def tglobal (n m : ℕ) : V n m ≃ₗ[R n m] H (T n m) 0 :=
  ((asSupport n m).trans (twistH0 m _)).trans (zeroIso (T n m)).symm.toLinearEquiv

lemma cglobal_cycle (p : V n m) : (zeroIso (C n m)).hom (cglobal n m p) = c0 p :=
  (zeroIso (C n m)).toLinearEquiv.apply_symm_apply _

lemma tglobal_cycle (p : V n m) :
    (zeroIso (T n m)).hom (tglobal n m p) =
      twistH0 m _ (asSupport n m p) :=
  (zeroIso (T n m)).toLinearEquiv.apply_symm_apply _

lemma iso_global (p : V n m) :
    (homologyFunctor _ 0).map (iso n m).hom (cglobal n m p) = tglobal n m p := by
  apply (zeroIso (T n m)).toLinearEquiv.injective
  change (zeroIso (T n m)).hom _ = (zeroIso (T n m)).hom _
  rw [iso_zero,tglobal_cycle]
  unfold degreeZero
  rw [atZero_apply,cglobal_cycle]
  change twistH0 m _ (asSupport n m ((covH0 n m).symm (covH0 n m p))) = _
  rw [LinearEquiv.symm_apply_apply]

def cRead (n m : ℕ) : H (C n m) 0 →ₗ[R n m] Orderings m → R n m :=
  (component n m).comp (cglobal n m).symm.toLinearMap

def tRead (n m : ℕ) : H (T n m) 0 →ₗ[R n m] Orderings m → R n m :=
  (component n m).comp (tglobal n m).symm.toLinearMap

lemma cRead_global (p : V n m) : cRead n m (cglobal n m p) = component n m p := by
  simp only [cRead,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]

lemma tRead_global (p : V n m) : tRead n m (tglobal n m p) = component n m p := by
  simp only [tRead,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]

lemma cRead_source (x : H (C n m) 0) :
    ((zeroIso (C n m)).hom x).val = covStart n m (cRead n m x) := by
  obtain ⟨p,rfl⟩ := (cglobal n m).surjective x
  rw [cRead_global,cglobal_cycle]
  rfl

lemma tRead_slot (y : H (T n m) 0) (E : Cell (count n m) 1) (σ : Orderings m) :
    slot E ((zeroIso (T n m)).hom y).val σ = embed n m (tRead n m y σ) := by
  obtain ⟨p,rfl⟩ := (tglobal n m).surjective y
  rw [tRead_global,tglobal_cycle]
  rfl

lemma iso_read (x : H (C n m) 0) :
    tRead n m ((homologyFunctor _ 0).map (iso n m).hom x) = cRead n m x := by
  obtain ⟨p,rfl⟩ := (cglobal n m).surjective x
  rw [iso_global,tRead_global,cRead_global]

lemma tRead_operator (y : H (T n m) 0) (E : Cell (count n m) 1) (f : K n m) :
    applyOp (slot E ((zeroIso (T n m)).hom y).val) f =
      ∑ σ : Orderings m, embed n m (tRead n m y σ) * perm n σ f := by
  exact Finset.sum_congr rfl fun σ _ => congrArg (· * perm n σ f) (tRead_slot y E σ)

end IsoComm.V19.Hilb.Compare
