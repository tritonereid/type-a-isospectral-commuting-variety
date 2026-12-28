import Proof.V24SingleMarkAmbient

/-! # Restriction from the unmarked ambient product -/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

theorem graph_empty (n m : ℕ) : graphIdeal n (∅ : Finset (Fin m)) = ⊥ := by
  rw [locus_ideal]
  apply eq_bot_iff.mpr
  intro x hx
  apply MvPolynomial.funext
  intro z
  rw [map_zero,← MvPolynomial.aeval_eq_eval]
  exact (MvPolynomial.mem_vanishingIdeal_iff.mp hx) z (by simp [locus])

def parameters (n m : ℕ) :
    ModuleCat.of (R n m) (R n m) ≅ faceModule n (∅ : Finset (Fin m)) :=
  (LinearEquiv.ofBijective (polyPack n ∅)
    ⟨(injective_iff_map_eq_zero _).mpr (fun p hp => by
      have := polyPack_eq_zero.mp hp
      rw [graph_empty,Submodule.mem_bot] at this
      exact this),polyPack_surjective n ∅⟩).toModuleIso

def ambientIso (n m : ℕ) : ambient n m ≅ polygraph n (∅ : Finset (Fin m)) :=
  (tildeSelf (R := targetRing n m)).symm ≪≫
    (tilde.functor (targetRing n m)).mapIso (parameters n m)

lemma parameters_restriction (n : ℕ) (i : Fin m) :
    (parameters n m).hom ≫ restriction n (mark i) =
      (ringRow (B := targetRing n m) (graphIdeal n {i})).g :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

lemma ambient_restriction (n : ℕ) (i : Fin m) :
    (ambientIso n m).hom ≫ polygraphMap n (mark i) = restrictDiagonal n i := by
  have e := congrArg (tilde.functor (targetRing n m)).map (parameters_restriction n i)
  rw [Functor.map_comp] at e
  rw [ambientIso,Iso.trans_hom,Category.assoc]
  exact (Category.id_comp _).trans e


end IsoComm.V23.SingleMark
