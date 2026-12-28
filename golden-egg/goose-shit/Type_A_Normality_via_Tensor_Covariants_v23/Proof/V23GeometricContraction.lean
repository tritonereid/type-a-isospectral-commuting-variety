import Proof.V23GeometricAction
import Proof.V23GeometricOrdered

/-!
# The local Hom from the dual bundle on each intersection

Evaluation on a finite projective module identifies sections on the
ordered correspondence with morphisms on the base. The construction
works for an arbitrary quasi-coherent target.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open Scheme.Modules Cech.Direct TensorProduct IsoComm.V19.Hilb.Affine
open IsoComm.V19.Hilb.Affine.Descent
open Glued Smooth External Cx Coloring
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 90000

section Evaluation
variable {B V W : Type} [CommRing B] [AddCommGroup V] [Module B V]
  [Module.Finite B V] [Module.Projective B V] [AddCommGroup W] [Module B W]

def paired : (V ⊗[B] W) ≃ₗ[B] (Module.Dual B V →ₗ[B] W) :=
  (TensorProduct.congr (Module.evalEquiv B V) (LinearEquiv.refl B W)).trans
    (dualTensorHomEquiv B (Module.Dual B V) W)

lemma paired_tmul (u : V) (x : W) (f : Module.Dual B V) :
    paired (u ⊗ₜ[B] x) f = f u • x := by simp [paired]

end Evaluation

variable {n m : ℕ} {S T : Finset (Fin (count n m))}
  (M : (Glued.base n m).Modules)

abbrev HomFace (S : Finset (Fin (count n m))) :=
  Local (dualBundle n m) M (baseFace S)

def homRead (hS : S.Nonempty) :
    HomFace M S ≃+ (Dual S →ₗ[A S] Sec (baseMap S hS) M) :=
  (Local.read (baseMap S hS) (baseFace_eq hS)).trans
    ((dualChart hS).arrowCongr (LinearEquiv.refl _ _)).toAddEquiv

lemma homRead_value (hS : S.Nonempty) (f : HomFace M S)
    (x : Sec (baseMap S hS) (dualBundle n m)) :
    homRead M hS f (dualChart hS x) = Local.app f (baseFace_eq hS).ge x := by
  change Local.read (baseMap S hS) (baseFace_eq hS) f
    ((dualChart hS).symm (dualChart hS x)) = _
  rw [LinearEquiv.symm_apply_apply,Local.read_apply]

lemma homRead_step (hS : S.Nonempty) (h : S ⊆ T) (f : HomFace M S) (x : Dual S) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
      Diagram.openInclusion (bAtlas n m) h hS
    homRead M (hS.mono h) (Local.restrict (face_mono (bAtlas n m).opens h) f) (dualRes hS h x) =
      openStep M (baseMap_comp h hS (hS.mono h)) (homRead M hS f x) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  obtain ⟨x,rfl⟩ := (dualChart hS).surjective x
  rw [← dualChart_natural,homRead_value,homRead_value,openStep_apply,openStep_apply]
  exact f.property (baseFace_eq hS).ge (range_mono (baseMap_comp h hS (hS.mono h))) x

lemma homRead_poly (hS : S.Nonempty) (p : R n m) (f : HomFace M S) (x : Dual S) :
    homRead M hS (Local.pre (dualPolynomial p).descend f) x =
      homRead M hS f (dualQ S p x) := by
  obtain ⟨x,rfl⟩ := (dualChart hS).surjective x
  have e : dualChart hS ((dualPolynomial p).descend.app (baseMap S hS ''ᵁ ⊤) x) =
      dualQ S p (dualChart hS x) := (dualPolynomial p).on_sections ⟨S,hS⟩ x
  rw [← e,homRead_value,homRead_value]
  rfl

lemma dual_step_ext (hS : S.Nonempty) (h : S ⊆ T)
    {W : Type} [AddCommGroup W] [Module (A T) W] {f g : Dual T →ₗ[A T] W}
    (hf : ∀ x : Dual S, f (dualRes hS h x) = g (dualRes hS h x)) : f = g := by
  let := (inclBase h).toAlgebra
  obtain ⟨e,he⟩ := (extends_iff _).mp (Procesi.dualExtension hS h)
  apply LinearMap.ext
  intro y
  obtain ⟨y,rfl⟩ := e.surjective y
  change A T ⊗[A S] Dual S at y
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul r x =>
    have hr : (r ⊗ₜ[A S] x) = r • (1 ⊗ₜ[A S] x) := by rw [smul_tmul',smul_eq_mul,mul_one]
    rw [hr,_root_.map_smul,he,_root_.map_smul,_root_.map_smul,hf]

variable [M.IsQuasicoherent]

def orderedPair (hS : S.Nonempty) :
    Sec (orderedMap S hS) (P (pr₁ n m) M) ≃+ HomFace M S := by
  have := Procesi.finite hS
  have := Procesi.projective hS
  exact (pullEquiv (orderedMap_pr₁ S hS) M).symm.toAddEquiv.trans
    (paired.toAddEquiv.trans (homRead M hS).symm)

lemma orderedPair_tmul (hS : S.Nonempty) (u : U S) (x : Sec (baseMap S hS) M) (f : Dual S) :
    homRead M hS (orderedPair M hS (pullEquiv (orderedMap_pr₁ S hS) M (u ⊗ₜ[A S] x))) f =
      f u • x := by
  have := Procesi.finite hS
  have := Procesi.projective hS
  change homRead M hS ((homRead M hS).symm (paired
    ((pullEquiv (orderedMap_pr₁ S hS) M).symm
      (pullEquiv (orderedMap_pr₁ S hS) M (u ⊗ₜ[A S] x))))) f = _
  rw [LinearEquiv.symm_apply_apply,AddEquiv.apply_symm_apply,paired_tmul]

theorem orderedPair_step (hS : S.Nonempty) (h : S ⊆ T)
    (x : Sec (orderedMap S hS) (P (pr₁ n m) M)) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
      Diagram.openInclusion (uAtlas n m) h hS
    orderedPair M (hS.mono h) (openStep (P (pr₁ n m) M)
      (orderedMap_comp h hS (hS.mono h)) x) =
      Local.restrict (face_mono (bAtlas n m).opens h) (orderedPair M hS x) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
    Diagram.openInclusion (uAtlas n m) h hS
  obtain ⟨y,rfl⟩ := (pullEquiv (orderedMap_pr₁ S hS) M).surjective x
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add,map_add,map_add,hy,hz,map_add,map_add]
  | tmul u x =>
    apply (homRead M (hS.mono h)).injective
    apply dual_step_ext hS h
    intro f
    rw [homRead_step,orderedPair_tmul,pullEquiv_natural (orderedMap_pr₁ S hS) M
      (orderedMap_pr₁ T (hS.mono h)) (baseMap_comp h hS (hS.mono h))
      (orderedMap_comp h hS (hS.mono h)),orderedPair_tmul]
    exact (congrArg (· • openStep M (baseMap_comp h hS (hS.mono h)) x)
      (dualRes_apply hS h f u)).trans
      (map_smulₛₗ (openStep M (baseMap_comp h hS (hS.mono h))) (f u) x).symm

theorem orderedPair_poly (hS : S.Nonempty) (p : R n m)
    (x : Sec (orderedMap S hS) (P (pr₁ n m) M)) :
    orderedPair M hS (algebraMap (R n m) (U S) p • x) =
      Local.pre (dualPolynomial p).descend (orderedPair M hS x) := by
  apply (homRead M hS).injective
  apply LinearMap.ext
  intro f
  rw [homRead_poly]
  obtain ⟨y,rfl⟩ := (pullEquiv (orderedMap_pr₁ S hS) M).surjective x
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
    rw [map_add,smul_add,map_add,map_add,LinearMap.add_apply,hy,hz,map_add,map_add,
      LinearMap.add_apply]
  | tmul u x =>
    rw [← _root_.map_smul,smul_tmul',smul_eq_mul,orderedPair_tmul,orderedPair_tmul]
    rfl

end IsoComm.V19.Hilb.Geometric
