import Proof.V23Germ410
import Proof.V19CovEdgeTrace
import Proof.V24FixedUniversal
import Proof.V24RingedFixed

/-! # Polynomial tests on the critical image in the complex of covariants -/

noncomputable section
namespace IsoComm.V23.Forward
open V19 V19.Cx V19.Hilb V19.Hilb.Compare V19.Hilb.External V19.Hyper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped Classical IsoComm.V23.Affine
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 95000
variable {n m : ℕ}

open Sheaves
variable (p : PrimeSpectrum (R n m)) (d : ℕ)

/-- The common kernel of the translated traces in the critical term is zero. -/
theorem detect (ha : (PrimeStratum p.asIdeal).rank = d) (x : atTerm p d)
    (h : ∀ H : R n m, (∑ σ, sGerm p d σ (qGerm p d H x)) = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := (readTerm p d).surjective x
  have hy : y ∈ Edge.blind p.asIdeal d := by
    intro H
    apply (readTerm p d).injective
    rw [map_sum,map_zero]
    simpa only [readTerm_q,readTerm_s] using h H
  rw [Edge.blind_zero p.asIdeal ha,Submodule.mem_bot] at hy
  rw [hy,map_zero]

abbrev termAt := ModuleCat.of (localRing p) (atTerm p d)
abbrev permAt (σ : Orderings m) : termAt p d ⟶ termAt p d :=
  ModuleCat.ofHom (sGerm p d σ)
abbrev polyAt (H : R n m) : termAt p d ⟶ termAt p d :=
  ModuleCat.ofHom (qGerm p d H)

variable {A : ModuleCat.{0} (localRing p)} {ρ : Orderings m → (A ⟶ A)}

/-- An equivariant map with polynomial-stable image is already zero when
the trace operator is zero on its source. -/
theorem vanish (ha : (PrimeStratum p.asIdeal).rank = d)
    (u : A ⟶ termAt p d) (hs : ∀ σ, ρ σ ≫ u = u ≫ permAt p d σ)
    (hq : ∀ H : R n m, ∃ a : A ⟶ A, a ≫ u = u ≫ polyAt p d H)
    (hz : (∑ σ, ρ σ) = 0) : u = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine detect p d ha (u x) ?_
  intro H
  obtain ⟨a,ha'⟩ := hq H
  have he : (∑ σ, u ≫ polyAt p d H ≫ permAt p d σ) = 0 := by
    simp only [← Category.assoc,← ha']
    simp only [Category.assoc,← hs,← Preadditive.comp_sum,← Preadditive.sum_comp,hz,
      zero_comp,comp_zero]
  have e := congrArg (fun v => ModuleCat.Hom.hom v x) he
  rw [ModuleCat.hom_sum,LinearMap.sum_apply] at e
  exact e

section
variable {D : Type 1} [Category.{0} D] [Preadditive D] [HasProducts.{0} D] [HasEqualizers D] {B : D}
    {π : Orderings m → (B ⟶ B)}

theorem trace_zero (s : Fixed.Laws π) (hz : IsZero (Ringed.fixed π)) :
    (∑ σ, π σ) = 0 := by
  have he := (Ringed.invariant_iff π (∑ σ, π σ)).mpr s.sum_fixed
  have h := hz.eq_of_tgt (equalizer.lift _ he) 0
  exact (equalizer.lift_ι _ he).symm.trans (by rw [h,zero_comp])

end
end IsoComm.V23.Forward
