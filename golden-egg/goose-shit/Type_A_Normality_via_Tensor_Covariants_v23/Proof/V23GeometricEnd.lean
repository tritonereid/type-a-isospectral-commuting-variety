import Proof.V23GeometricDual
import Proof.V23GeometricOperators
import Proof.V23GeometricLift
import Proof.V19CxTwistMap

/-! # Global endomorphisms of the dual Procesi bundle are polynomial tuples -/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open scoped Classical
open Scheme.Modules Glued TensorProduct IsoComm.V19.Hilb.Affine IsoComm.V19.Hilb.Affine.Descent
open Cx Coloring External Smooth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

lemma step_ext (hS : S.Nonempty) (h : S ⊆ T) {f g : Module.End (A T) (Dual T)}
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

lemma dualEnd_unique (hS : S.Nonempty) (h : S ⊆ T)
    (F : operators S ∅) (G : operators T ∅)
    (e : ∀ x, dualEnd (hS.mono h) G (dualRes hS h x) = dualRes hS h (dualEnd hS F x)) :
    G.val = F.val := by
  have he : G = ⟨F.val,operators_mono h F.property⟩ := by
    apply (dualEnd (hS.mono h)).injective
    exact step_ext hS h (fun x => (e x).trans (dualEnd_step hS h F x).symm)
  exact congrArg Subtype.val he

variable (f : dualBundle n m ⟶ dualBundle n m)

def chartEnd (hS : S.Nonempty) : Module.End (A S) (Dual S) :=
  (dualChart hS).toLinearMap.comp ((sectionsMap f (baseMap S hS)).comp
    (dualChart hS).symm.toLinearMap)

lemma chartEnd_value (hS : S.Nonempty) (x : Sec (baseMap S hS) (dualBundle n m)) :
    chartEnd f hS (dualChart hS x) =
      dualChart hS (f.app (baseMap S hS ''ᵁ ⊤) x) := by
  change dualChart hS (sectionsMap f (baseMap S hS) ((dualChart hS).symm _)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma chartEnd_step (hS : S.Nonempty) (h : S ⊆ T) (x : Dual S) :
    chartEnd f (hS.mono h) (dualRes hS h x) = dualRes hS h (chartEnd f hS x) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  obtain ⟨x,rfl⟩ := (dualChart hS).surjective x
  rw [← dualChart_natural,chartEnd_value,chartEnd_value,← dualChart_natural,
    openStep_apply,openStep_apply,Cartesian.app_along]

lemma chartEnd_ext {f g : dualBundle n m ⟶ dualBundle n m}
    (h : ∀ S : Finset (Fin (count n m)), ∀ hS : S.Nonempty, chartEnd f hS = chartEnd g hS) :
    f = g := by
  apply Cartesian.hom_ext_sections (E:=Procesi.dualDiagram n m)
  intro i x
  exact (chartEnd_value f i.property x).symm.trans
    ((DFunLike.congr_fun (h i.val i.property) (dualChart i.property x)).trans
      (chartEnd_value g i.property x))

def localOp (hS : S.Nonempty) : operators S ∅ := (dualEnd hS).symm (chartEnd f hS)

lemma localOp_step (hS : S.Nonempty) (h : S ⊆ T) :
    (localOp f (hS.mono h)).val = (localOp f hS).val := by
  apply dualEnd_unique hS h
  intro x
  rw [localOp,localOp,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,chartEnd_step]

lemma full_nonempty (n m : ℕ) : (Finset.univ : Finset (Fin (count n m))).Nonempty :=
  ⟨Curve.xindex n m,Finset.mem_univ _⟩

def globalOp : Op n m := (localOp f (full_nonempty n m)).val

lemma globalOp_eq (hS : S.Nonempty) : globalOp f = (localOp f hS).val :=
  localOp_step f hS (Finset.subset_univ _)

theorem globalOp_regular (σ : Orderings m) : ∃ p : R n m, embed n m p = globalOp f σ := by
  have h : ∀ S : Finset (Fin (count n m)), S.Nonempty → globalOp f ∈ operators S ∅ := by
    intro S hS
    rw [globalOp_eq f hS]
    exact (localOp f hS).property
  obtain ⟨p,_,hp⟩ := Incidence.global_twist.mp h σ
  exact ⟨p,hp⟩

theorem globalOp_injective (n m : ℕ) : Function.Injective (globalOp (n:=n) (m:=m)) := by
  intro f g h
  apply chartEnd_ext
  intro S hS
  apply (dualEnd hS).symm.injective
  exact Subtype.ext ((globalOp_eq f hS).symm.trans (h.trans (globalOp_eq g hS)))

def tupleMap (a : Orderings m → R n m) :
    Cartesian.Morphism (Procesi.dualDiagram n m) (Procesi.dualDiagram n m) where
  app i := dualEnd i.property ⟨Curve.offer n m a,Curve.offer_mem a i.property⟩
  natural := fun {i j} h x => dualEnd_step i.property (show i.val ⊆ j.val from h)
    ⟨Curve.offer n m a,Curve.offer_mem a i.property⟩ x

lemma chartEnd_tuple (hS : S.Nonempty) (a : Orderings m → R n m) :
    chartEnd (tupleMap a).descend hS =
      dualEnd hS ⟨Curve.offer n m a,Curve.offer_mem a hS⟩ := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (dualChart hS).surjective x
  rw [chartEnd_value]
  exact (tupleMap a).on_sections ⟨S,hS⟩ x

lemma globalOp_tuple (a : Orderings m → R n m) :
    globalOp (tupleMap a).descend = Curve.offer n m a := by
  rw [globalOp,localOp,chartEnd_tuple,AddEquiv.symm_apply_apply]

end IsoComm.V19.Hilb.Geometric
