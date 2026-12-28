import Proof.V19DepthGeometry32
import Proof.V19CovChowReduction
import Proof.V19CovReduction
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# The global Hilbert–Chow morphism and its fibre product

The target of Hilbert–Chow is the affine quotient by permutations.
On every chart the map from the ordered scheme to the fibre product
is a surjective closed immersion.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Smooth Hilb.Symmetric
open scoped Classical
set_option synthInstance.maxHeartbeats 100000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

abbrev symmetric (n m : ℕ) := Spec (.of (Symmetric.B n m))

abbrev quotient (n m : ℕ) : Spec (.of (R n m)) ⟶ symmetric n m :=
  Spec.map (CommRingCat.ofHom (algebraMap (Symmetric.B n m) (R n m)))

abbrev cycle (S : Finset (Fin (count n m))) : Spec (.of (A S)) ⟶ symmetric n m :=
  Spec.map (CommRingCat.ofHom (algebraMap (Symmetric.B n m) (A S)))

lemma cycle_nat (h : S ⊆ T) (_hS : S.Nonempty) (_hT : T.Nonempty) :
    (bAtlas n m).incl h ≫ cycle S = cycle T := by
  erw [Atlas.incl,cycle,cycle,← Spec.map_comp]
  rfl

def hilbertChow (n m : ℕ) : base n m ⟶ symmetric n m :=
  (bAtlas n m).desc (fun S _ => cycle S) cycle_nat

@[reassoc] lemma baseMap_hilbertChow (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    baseMap S hS ≫ hilbertChow n m = cycle S :=
  (bAtlas n m).chart_desc _ cycle_nat S hS

lemma pr₁_hilbertChow (n m : ℕ) : pr₁ n m ≫ hilbertChow n m = pr₂ n m ≫ quotient n m := by
  apply (uAtlas n m).hom_ext
  intro S hS
  change orderedMap S hS ≫ _ = orderedMap S hS ≫ _
  rw [orderedMap_pr₁_assoc,orderedMap_pr₂_assoc,baseMap_hilbertChow,forgetOrder,cycle,support,
    quotient,← Spec.map_comp,← Spec.map_comp]
  rfl

abbrev product (n m : ℕ) := pullback (hilbertChow n m) (quotient n m)

def joint (n m : ℕ) : ordered n m ⟶ product n m :=
  pullback.lift (pr₁ n m) (pr₂ n m) (pr₁_hilbertChow n m)

@[reassoc] lemma joint_fst (n m : ℕ) :
    joint n m ≫ pullback.fst _ _ = pr₁ n m := pullback.lift_fst _ _ _

@[reassoc] lemma joint_snd (n m : ℕ) :
    joint n m ≫ pullback.snd _ _ = pr₂ n m := pullback.lift_snd _ _ _

def jointLocal (S : Finset (Fin (count n m))) :
    Spec (.of (U S)) ⟶ pullback (cycle S) (quotient n m) :=
  Spec.map (CommRingCat.ofHom (Symmetric.mult S).toRingHom) ≫
    (pullbackSpecIso (Symmetric.B n m) (A S) (R n m)).inv

@[reassoc] lemma jointLocal_fst (S : Finset (Fin (count n m))) :
    jointLocal S ≫ pullback.fst _ _ = forgetOrder S := by
  rw [jointLocal,Category.assoc,pullbackSpecIso_inv_fst',← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => (Symmetric.mult S).commutes a))

@[reassoc] lemma jointLocal_snd (S : Finset (Fin (count n m))) :
    jointLocal S ≫ pullback.snd _ _ = support S := by
  rw [jointLocal,Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun p => (one_mul (onChart S p)))

lemma jointLocal_closed (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsClosedImmersion (jointLocal S) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Symmetric.mult S).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (mult_surjective hS)
  unfold jointLocal
  infer_instance

lemma jointLocal_surjective (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Surjective (jointLocal S) := by
  have : Surjective (Spec.map (CommRingCat.ofHom (Symmetric.mult S).toRingHom)) := by
    refine ⟨(PrimeSpectrum.isHomeomorph_comap (Symmetric.mult S).toRingHom ?_
      (ker_nilradical S).le).surjective⟩
    intro x
    exact ⟨1,Nat.one_pos,mult_surjective hS (x ^ 1)⟩
  unfold jointLocal
  infer_instance

end IsoComm.V19.Hilb.Glued
