import Proof.V19CovCycleFiber

/-!
# Definition 3.1. The Hilbert–Chow map counts actual stalk lengths
-/

noncomputable section
namespace IsoComm.V19.Hilb.Cycle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame Global.Universal
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {m : ℕ} {k : Type} [Field k] [Algebra ℂ k] [IsAlgClosed k]
    (F : Global.Points 0 m k) (u : R 0 m →ₐ[ℂ] k)

/-- Every representative of the Hilbert–Chow image enumerates precisely
the points of the pulled-back universal closed subscheme, with their
local lengths. Its two plane coordinates are the values of the mark
at the corresponding sections. -/
theorem hilbert_chow (h : image F u) :
    ∃ e : Fin m → (Global.aff k ⟶ familyFiber F),
      (∀ i, e i ≫ pullback.fst _ _ = 𝟙 _) ∧
      (∀ i, e i ≫ pullback.snd _ _ ≫ into m ≫ Global.mark 1 m =
        Global.contramap (location (Punctual.tuple u i))) ∧
      ∀ t : PrimeSpectrum k, Function.Surjective (fun i => e i t) ∧
        ∀ x : familyFiber F, Module.length (stalk F x) (stalk F x) =
          ((Finset.univ.filter fun i => e i t = x).card : ℕ∞) := by
  obtain ⟨a,ha,hb,hc⟩ := weighted_image F u h
  refine ⟨fun i => embedPoint F (a i),fun i => embedding F _,
    fun i => coordinates F _ _ (ha i),fun t => ?_⟩
  constructor
  · intro x
    obtain ⟨p,hp⟩ := (familyIso F).hom.surjective x
    obtain ⟨i,hi⟩ := hb p
    refine ⟨i,(embedded_point F (a i) t).trans ?_⟩
    exact (congrArg (fun z => (familyIso F).hom z) hi).trans hp
  · intro x
    obtain ⟨p,rfl⟩ := (familyIso F).hom.surjective x
    change PrimeSpectrum (Q (ideal F)) at p
    erw [fiber_length,hc]
    congr 2
    apply Finset.filter_congr
    intro i _
    erw [embedded_point]
    exact ⟨fun e => congrArg (fun z => (familyIso F).hom z) e,
      fun e => (familyIso F).hom.homeomorph.injective e⟩

end IsoComm.V19.Hilb.Cycle
