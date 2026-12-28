import Proof.V19CxFrameRepresent
import Proof.V19CxFrameZariski

/-!
# Affine chart representation of finite locally free plane families
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


variable (a : ↥S) [Algebra ℂ T]

theorem point_free (f : A S →ₐ[ℂ] T) :
    Module.Finite T (Plane T ⧸ (point a f).1.val) ∧
    Module.Free T (Plane T ⧸ (point a f).1.val) ∧
    ∀ p : PrimeSpectrum T, Module.rankAtStalk (Plane T ⧸ (point a f).1.val) p = m := by
  have := Module.Finite.equiv (pointBasis a f)
  have := Module.Free.of_equiv (pointBasis a f)
  refine ⟨inferInstance,inferInstance,fun p => ?_⟩
  let _ : Nontrivial T := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free,← (pointBasis a f).finrank_eq,Module.finrank_pi,
    Fintype.card_fin]
  rfl

def singleIndex (i : Fin (count n m)) : ↥({i} : Finset (Fin (count n m))) :=
  ⟨i,Finset.mem_singleton_self i⟩

theorem affine_classify (n : ℕ) (I : Ideal (Plane T)) [Module.Finite T (Plane T ⧸ I)]
    [Module.Projective T (Plane T ⧸ I)] (h : ∀ p : PrimeSpectrum T,
      Module.rankAtStalk (Plane T ⧸ I) p = m) (x y : Fin n → T) :
    Ideal.span {s : T | ∃ i : Fin (count n m),
      ∃! f : A {i} →ₐ[ℂ] Localization.Away s,
        (family (singleIndex i)).map (MvPolynomial.map f.toRingHom) = baseIdeal (Localization.Away s) I ∧
        (∀ j, f (sx {i} j) = algebraMap T (Localization.Away s) (x j)) ∧
        ∀ j, f (sy {i} j) = algebraMap T (Localization.Away s) (y j)} = ⊤ := by
  apply top_unique
  rw [← cover I n h]
  apply Ideal.span_mono
  rintro s ⟨i,hi⟩
  let B := Localization.Away s
  let J : Chart {i} B := ⟨baseIdeal B I,by
    rintro ⟨k,hk⟩
    obtain rfl := Finset.mem_singleton.mp hk
    exact hi⟩
  let Q : Marked {i} B := (J,algebraMap T B ∘ x,algebraMap T B ∘ y)
  let e := represent (singleIndex i) B
  refine ⟨i,e.symm Q,?_,?_⟩
  · obtain ⟨h₁,h₂,h₃⟩ := represent_inverse (singleIndex i) Q
    exact ⟨h₁,congrFun h₂,congrFun h₃⟩
  · rintro f ⟨h₁,h₂,h₃⟩
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (Subtype.ext ((represent_ideal _ _).trans h₁))
      (Prod.ext (funext h₂) (funext h₃))

end IsoComm.V19.Hilb.Frame

