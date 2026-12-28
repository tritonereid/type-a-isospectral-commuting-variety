import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Computing derived functors by a class of resolutions

A class containing the injectives and closed under cokernels of
monomorphisms between its members can be used to compute the derived functor
of an additive functor exact on these short sequences. The argument works
for bounded below complexes and uses the actual comparison map to the
right derived functor.
-/

noncomputable section
namespace IsoComm.V23.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- An exactness criterion for computing a right derived functor. -/
structure Coresolving (P : C → Prop) (G : C ⥤ D) [G.Additive] : Prop where
  inj : ∀ I, Injective I → P I
  quotient : ∀ (S : ShortComplex C), S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃
  exact : ∀ (S : ShortComplex C), S.ShortExact → P S.X₁ → P S.X₂ → (S.map G).ShortExact

namespace Coresolving
variable {P : C → Prop} {G : C ⥤ D} [G.Additive] (h : Coresolving P G)
  (K : CochainComplex C ℤ)

private def piece (i : ℤ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles i) (K.toCycles i (i+1)) (by
    rw [← cancel_mono (K.iCycles (i+1)), Category.assoc, toCycles_i, iCycles_d, zero_comp])

private lemma edge (ha : K.Acyclic) (i : ℤ) : (piece K i).ShortExact := by
  let T := ShortComplex.mk _ _ (K.iCycles_d i (i+1))
  have ht : T.Exact := T.exact_of_f_is_kernel (K.cyclesIsKernel i (i+1) (by simp))
  let φ : piece K i ⟶ T :=
    ⟨𝟙 _, 𝟙 _, K.iCycles (i+1), by simp [T,piece], by simp [T,piece]⟩
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (K.iCycles (i+1)))
  refine { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr ht
           mono_f := inferInstanceAs (Mono (K.iCycles i))
           epi_g := ?_ }
  let e := K.cyclesIsoSc' i (i+1) (i+2) (by simp) (by simp; omega)
  have he : K.toCycles i (i+1) = (K.sc' i (i+1) (i+2)).toCycles ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact K.toCycles_cyclesIsoSc'_hom _ _ _ _ _
  have ht' : (K.sc' i (i+1) (i+2)).Exact :=
    (K.exactAt_iff' i (i+1) (i+2) (by simp) (by simp; omega)).mp (ha (i+1))
  have := ht'.epi_toCycles
  change Epi (K.toCycles i (i+1))
  rw [he]
  infer_instance

include h

private lemma cycles (ha : K.Acyclic) (n : ℤ) [K.IsStrictlyGE n]
    (hp : ∀ i, P (K.X i)) (i : ℤ) : P (K.cycles i) := by
  have hz (j : ℤ) (hj : j < n) : P (K.cycles j) :=
    h.inj _ (IsZero.of_mono (K.iCycles j) (K.isZero_of_isStrictlyGE n j hj)).injective
  by_cases hi : i < n
  · exact hz _ hi
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = n - 1 + j := ⟨(i-(n-1)).toNat, by omega⟩
  clear hi
  induction j with
  | zero => exact hz _ (by omega)
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact h.quotient _ (edge K ha (n-1+j)) ih (hp _)

/-- Dimension shifting: applying the functor to an acyclic complex consisting
of objects in the given class still gives an acyclic complex. -/
theorem acyclic (ha : K.Acyclic) (n : ℤ) [K.IsStrictlyGE n]
    (hp : ∀ i, P (K.X i)) : ((G.mapHomologicalComplex _).obj K).Acyclic := by
  have he (i : ℤ) := h.exact _ (edge K ha i) (h.cycles K ha n hp i) (hp i)
  intro i
  rw [exactAt_iff' _ (i-1) i (i+1) (by simp) (by simp)]
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  change kernel.ι (G.map (K.d i (i+1))) ≫ cokernel.π (G.map (K.d (i-1) i)) = 0
  apply (he i).exact.comp_eq_zero
  · have : Mono (G.map (K.iCycles (i+1))) := (he (i+1)).mono_f
    change _ ≫ G.map (K.toCycles i (i+1)) = 0
    rw [← cancel_mono (G.map (K.iCycles (i+1))), Category.assoc,
      ← G.map_comp, toCycles_i, kernel.condition, zero_comp]
  · have : Epi (G.map (K.toCycles (i-1) i)) := by
      have a := (he (i-1)).epi_g
      change Epi (G.map (K.toCycles (i-1) (i-1+1))) at a
      rwa [sub_add_cancel] at a
    change G.map (K.iCycles i) ≫ _ = 0
    rw [← cancel_epi (G.map (K.toCycles (i-1) i)), ← Category.assoc,
      ← G.map_comp, toCycles_i, cokernel.condition, comp_zero]

end Coresolving
end IsoComm.V23.Support
