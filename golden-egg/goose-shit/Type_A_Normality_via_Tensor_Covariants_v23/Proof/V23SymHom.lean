import Proof.V23SymPower
import Proof.V23Pullback

/-! # Intertwiners with the actual symmetric-power source in (2) -/

noncomputable section
namespace IsoComm.V23.Tensors
open V19 Cov Matrix
open scoped TensorProduct
attribute [local instance] V19.normAlg V19.normMod
local instance normGroup (n : ℕ) : AddCommGroup (Norm n) :=
  (inferInstance : CommRing (Norm n)).toAddCommGroup
local instance normMonoid (n : ℕ) : AddCommMonoid (Norm n) :=
  (normGroup n).toAddCommMonoid
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ}

abbrev TensorHom (n m : ℕ) := maps (rho n) m
abbrev SymHom (n m : ℕ) := symMaps (rho n) m

lemma symmetric_iff (f : TensorHom n m) :
    matrixModel (rho n) m f ∈ SymSource n m ↔ Symmetric f.val := by
  rw [symmetric_words]
  constructor
  · intro h σ s
    apply (components n m (Norm n)).injective
    funext r
    exact h σ r s
  · intro h σ r s
    exact congrArg (fun y : Target n m (Norm n) => components n m (Norm n) y r) (h σ s)

def precompose (n m : ℕ) : SymHom n m →ₗ[ℂ] TensorHom n m where
  toFun f := ⟨f.val.comp (projection n m),(mem_symMaps _ _).mp f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem precompose_injective (n m : ℕ) : Function.Injective (precompose n m) := by
  intro f g h
  apply Subtype.ext
  ext x : 1
  obtain ⟨y,rfl⟩ := onto n m x
  exact congrArg (fun F : TensorHom n m => F.val y) h

theorem precompose_range (f : TensorHom n m) :
    f ∈ LinearMap.range (precompose n m) ↔ Symmetric f.val := by
  constructor
  · rintro ⟨g,rfl⟩
    exact symmetric_projection (W := Target n m (Norm n)) g.val
  · intro h
    have e : (descend f.val h).comp (projection n m) = f.val :=
      LinearMap.ext fun _ => rfl
    exact ⟨⟨descend f.val h,(mem_symMaps _ _).mpr (by rw [e]; exact f.property)⟩,Subtype.ext e⟩

def symEncode (n m : ℕ) : SymHom n m →ₗ[ℂ] SymSource n m :=
  ((matrixModel (rho n) m).toLinearMap.comp (precompose n m)).codRestrict _
    (fun f => (symmetric_iff _).mpr (symmetric_projection f.val))

theorem symEncode_bijective (n m : ℕ) : Function.Bijective (symEncode n m) := by
  constructor
  · intro f g h
    exact precompose_injective n m
      ((matrixModel (rho n) m).injective (congrArg Subtype.val h))
  · rintro ⟨x,hx⟩
    obtain ⟨f,rfl⟩ := (matrixModel (rho n) m).surjective x
    obtain ⟨g,rfl⟩ := (precompose_range f).mpr ((symmetric_iff f).mp hx)
    exact ⟨g,rfl⟩

def symMatrix (n m : ℕ) : SymHom n m ≃ₗ[ℂ] SymSource n m :=
  LinearEquiv.ofBijective _ (symEncode_bijective n m)

def polygraph (n m : ℕ) : SymHom n m ≃ₗ[ℂ] Polygraph.Coordinate n m :=
  (symMatrix n m).trans (symmetricPolygraph n m)

def coefficients (n m : ℕ) : TensorHom n m ≃ₗ[ℂ] cov n m :=
  (matrixModel (rho n) m).trans (tensorEquiv n m)

end IsoComm.V23.Tensors
