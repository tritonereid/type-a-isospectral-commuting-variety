import Proof.V19CovGenerate
import Proof.V19DepthY

/-!
# Flatness of the covariant module over the second coordinates

The Reynolds projection commutes with every intertwiner, in particular scalar
multiplication by each invariant polynomial in the eigenvalues. This provides
a retract over ℂ[b₁,…,bₙ] of the full matrix module over the normalization.
-/
noncomputable section
namespace IsoComm.V19
open Chart.Row Coloring Diag Cov Equiv MvPolynomial Matrix Reynolds FFT
variable {n m : ℕ}

attribute [local instance] IsoComm.V19.normAlg IsoComm.V19.normMod
local instance ynMod (n : ℕ) : Module (Y n) (Norm n) := Algebra.toModule


namespace Reynolds
variable {G V : Type} [AddCommGroup V] [Module ℂ V] {A : G → V →ₗ[ℂ] V}

lemma projection_inter (h : IsCompl (fixed A) (differences A))
    (f : V →ₗ[ℂ] V) (hf : ∀ g x, f (A g x) = A g (f x)) (x : V) :
    let P := (fixed A).projection (differences A) h
    P (f x) = f (P x) := by
  let P := (fixed A).projection (differences A) h
  have hv : f (P x) ∈ fixed A :=
    fun g => by rw [← hf,show A g (P x) = P x from Submodule.projection_apply_mem h x g]
  have hw := differences_natural f hf (Submodule.sub_projection_mem h x)
  change f (x - P x) ∈ differences A at hw
  rw [map_sub] at hw
  have ha : P (f x - f (P x)) = 0 := Submodule.projection_apply_of_mem_right h hw
  have hb : P (f (P x)) = f (P x) := Submodule.projection_apply_of_mem_left h hv
  rw [map_sub,hb,sub_eq_zero] at ha
  exact ha

end Reynolds

namespace FFT

lemma eigen_bCoeff (P : Y n) : eigenMap n (bCoeff n P) = bMap n P := by
  have he : (eigenMap n).comp (bCoeff n) = bMap n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,bCoeff_X,bMap_X,eigenMap,aeval_X]
    rfl
  exact DFunLike.congr_fun he P

theorem complement (n m : ℕ) :
    IsCompl (fixed (act (rho n) m)) (differences (act (rho n) m)) :=
  complementary covered

def avgMap (n m : ℕ) : Tensor n m (Norm n) →ₗ[Y n] Tensor n m (Norm n) where
  toFun := (fixed (act (rho n) m)).projection _ (complement n m)
  map_add' _ _ := map_add _ _ _
  map_smul' P T := by
    have hf : ∀ g, rho n g (bMap n P) = bMap n P := by
      rw [← eigen_bCoeff]; exact eigen_fixed _
    exact projection_inter (complement n m) (scale (bMap n P)) (scale_inter hf) T

lemma avgMap_fixed (T : Tensor n m (Norm n)) : avgMap n m T ∈ space (rho n) m :=
  (fixed_iff _ _).mp (Submodule.projection_apply_mem (complement n m) T)

lemma avgMap_eq {T : Tensor n m (Norm n)} (h : T ∈ space (rho n) m) : avgMap n m T = T :=
  Submodule.projection_apply_of_mem_left (complement n m) ((fixed_iff _ _).mpr h)

def tableY (n m : ℕ) : Tensor n m (Norm n) →ₗ[Y n] Entries n m where
  toFun := table n m
  map_add' _ _ := map_add _ _ _
  map_smul' P T := by
    change table n m (scale (bMap n P) T) = bCoeff n P • table n m T
    rw [table_scale,← eigen_bCoeff,restrict_eigen]

def fixedY (n m : ℕ) : Submodule (Y n) (Tensor n m (Norm n)) :=
  LinearMap.range (avgMap n m)

lemma mem_fixedY {T : Tensor n m (Norm n)} :
    T ∈ fixedY n m ↔ T ∈ space (rho n) m := by
  constructor
  · rintro ⟨S,rfl⟩; exact avgMap_fixed _
  · intro h; exact ⟨_,avgMap_eq h⟩

def fixedTable (n m : ℕ) : fixedY n m →ₗ[Y n] cov n m where
  toFun T := ⟨tableY n m T.val,mem_cov.mpr
    ⟨⟨T.val,mem_fixedY.mp T.property⟩,(table_diag _).symm⟩⟩
  map_add' _ _ := Subtype.ext (map_add (tableY n m) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (tableY n m) _ _)

lemma fixedTable_bijective (n m : ℕ) : Function.Bijective (fixedTable n m) := by
  constructor
  · intro T U h
    let S : TensorCov n m := ⟨T.val,mem_fixedY.mp T.property⟩
    let R : TensorCov n m := ⟨U.val,mem_fixedY.mp U.property⟩
    have he : table n m S.val = table n m R.val := congrArg Subtype.val h
    rw [table_diag,table_diag] at he
    exact Subtype.ext (congrArg (fun X : TensorCov n m => X.val) (diag_injective _ _ he))
  · rintro ⟨F,hF⟩
    obtain ⟨T,rfl⟩ := mem_cov.mp hF
    exact ⟨⟨T.val,mem_fixedY.mpr T.property⟩,Subtype.ext (table_diag T)⟩

lemma flat_fun (R M ι : Type) [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    [Module.Flat R M] : Module.Flat R (ι → M) :=
  Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι (fun _ => M)).symm

lemma flat_tensor (n m : ℕ) [Module.Flat (Y n) (Norm n)] :
    Module.Flat (Y n) (Tensor n m (Norm n)) := by
  let := flat_fun (Y n) (Norm n) (Word n m)
  let := flat_fun (Y n) (Word n m → Norm n) (Word n m)
  exact Module.Flat.of_linearEquiv (Matrix.ofLinearEquiv (Y n)).symm

lemma flat_fixedY (n m : ℕ) [Module.Flat (Y n) (Norm n)] : Module.Flat (Y n) (fixedY n m) := by
  let := flat_tensor n m
  apply Module.Flat.of_retract (fixedY n m).subtype (avgMap n m).rangeRestrict
  exact LinearMap.ext fun T => Subtype.ext (avgMap_eq (mem_fixedY.mp T.property))

end FFT

/-- The Reynolds direct factor retains flatness over the ordered second
coordinates. The independent chart proof supplies the flatness instance. -/
theorem flat_cov (n m : ℕ) [Module.Flat (Y n) (Norm n)] : Module.Flat (Y n) (cov n m) := by
  let := flat_fixedY n m
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective
    (fixedTable n m) (fixedTable_bijective n m)).symm

end IsoComm.V19
