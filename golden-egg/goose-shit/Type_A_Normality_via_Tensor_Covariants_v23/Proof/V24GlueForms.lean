import Proof.V24GlueSemilinear
import Proof.V23KoszulFixedChange

/-! # Semilinear restriction of alternating forms and invariant terms

These operations record the ring homomorphism in the type of the transition
map, as required for affine descent. Their evaluation on vectors coming from
the smaller ring characterizes the resulting forms uniquely.
-/

noncomputable section
namespace IsoComm.V23.Pair.Point
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx V19.Hilb.External V19.Hilb.Glued
open V19.Hilb.Affine V19.Hilb.Affine.Descent
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 840000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Koszul

variable {D E M N G ι : Type} [CommRing D] [CommRing E] {r : D →+* E}
  [AddCommGroup M] [Module D M] [AddCommGroup N] [Module E N]
  [Group G] [MulAction G ι] [Fintype ι]

def asLinear (f : M →ₛₗ[r] N) :
    letI := Module.compHom N r
    M →ₗ[D] N := by
  letI := Module.compHom N r
  exact { toFun := f, map_add' := map_add f, map_smul' := f.map_smulₛₗ }

variable (f : M →ₛₗ[r] N)

lemma base_of_extends
    (hf : Extends (V:=ModuleCat.of D M) (W:=ModuleCat.of E N) (CommRingCat.ofHom r) f) :
    letI := r.toAlgebra
    letI := Module.compHom N r
    letI : IsScalarTower D E N := IsScalarTower.of_compHom _ _ _
    IsBaseChange E (asLinear f) := by
  let := r.toAlgebra
  let := Module.compHom N r
  let : IsScalarTower D E N := IsScalarTower.of_compHom _ _ _
  obtain ⟨e,he⟩ := (extends_iff _).mp hf
  exact IsBaseChange.of_equiv e he

def mapForm (ι : Type) [Fintype ι] (q : ℕ) : Form D ι M q →ₛₗ[r] Form E ι N q := by
  letI := r.toAlgebra
  letI := Module.compHom N r
  letI : IsScalarTower D E N := IsScalarTower.of_compHom _ _ _
  exact semi r rfl (extendForm E (asLinear f) q)

lemma mapForm_apply (q : ℕ) (z : Form D ι M q) (v : Fin q → ι → D) :
    letI := r.toAlgebra
    mapForm f ι q z (scalar D E ι ∘ v) = f (z v) := by
  let := r.toAlgebra
  let := Module.compHom N r
  let : IsScalarTower D E N := IsScalarTower.of_compHom _ _ _
  exact extendForm_apply E (asLinear f) q z v

variable (σ : Representation D G M) (τ : Representation E G N)
  (h : ∀ (g : G) (m : M), f (σ g m) = τ g (f m))

def mapFixed (ι : Type) [Fintype ι] [MulAction G ι] (q : ℕ) :
    fixedForm σ ι q →ₛₗ[r] fixedForm τ ι q := by
  letI := r.toAlgebra
  letI := Module.compHom N r
  letI : IsScalarTower D E N := IsScalarTower.of_compHom _ _ _
  exact semi r rfl (extendFixed (asLinear f) σ τ h ι q)

lemma mapFixed_apply (q : ℕ) (z : fixedForm σ ι q) (v : Fin q → ι → D) :
    letI := r.toAlgebra
    (mapFixed f σ τ h ι q z).val (scalar D E ι ∘ v) = f (z.val v) :=
  mapForm_apply f q z.val v

section Average
variable [Fintype G] [Invertible (Fintype.card G : D)] [Invertible (Fintype.card G : E)]

lemma mapFixed_project (q : ℕ) (z : Form D ι M q) :
    mapFixed f σ τ h ι q (project (formAction σ ι q) z) =
      project (formAction τ ι q) (mapForm f ι q z) := by
  let := r.toAlgebra
  let := Module.compHom N r
  let : IsScalarTower D E N := IsScalarTower.of_compHom _ _ _
  exact onFixed_project (formAction σ ι q) (formAction τ ι q)
    (extendForm E (asLinear f) q) (extendForm_action (asLinear f) σ τ h q) z

lemma mapFixed_extends
    (hf : Extends (V:=ModuleCat.of D M) (W:=ModuleCat.of E N) (CommRingCat.ofHom r) f)
    (q : ℕ) :
    Extends (V:=ModuleCat.of D (fixedForm σ ι q)) (W:=ModuleCat.of E (fixedForm τ ι q))
      (CommRingCat.ofHom r) (mapFixed f σ τ h ι q) := by
  let := r.toAlgebra
  let := Module.compHom N r
  let : IsScalarTower D E N := IsScalarTower.of_compHom _ _ _
  exact extends_base r (inferInstanceAs (IsScalarTower D E (fixedForm τ ι q)))
    (extendFixed (asLinear f) σ τ h ι q) _ (fun _ => rfl)
    (extendFixed_base (asLinear f) σ τ h (base_of_extends f hf) q)

end Average

variable [DecidableEq ι] (δ : ι → Module.End D M) (ε : ι → Module.End E N)

lemma mapFixed_diff (hd : ∀ i m, f (δ i m) = ε i (f m))
    (hδ : ∀ (g : G) (i : ι) (m : M), σ g (δ i m) = δ (g • i) (σ g m))
    (hε : ∀ (g : G) (i : ι) (n : N), τ g (ε i n) = ε (g • i) (τ g n))
    (q : ℕ) (z : fixedForm σ ι (q+1)) :
    mapFixed f σ τ h ι q (fixedDiff σ δ hδ q z) =
      fixedDiff τ ε hε q (mapFixed f σ τ h ι (q+1) z) := by
  let := r.toAlgebra
  let := Module.compHom N r
  let : IsScalarTower D E N := IsScalarTower.of_compHom _ _ _
  exact extendFixed_diff (asLinear f) σ τ h δ ε hd hδ hε q z

end IsoComm.V23.Pair.Point
