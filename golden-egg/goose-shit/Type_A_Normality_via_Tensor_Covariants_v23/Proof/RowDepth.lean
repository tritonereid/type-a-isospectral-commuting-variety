import Proof.RowAlternating

/-!
# Depth of the row complex

Depth bounds descend along split injections, also after localization. Thus the
acyclicity tests on terms of the row complex follow from the corresponding
tests on products of decorated determinants, without alternation conditions.
-/

noncomputable section
namespace IsoComm

open CategoryTheory CategoryTheory.Abelian

namespace Acyclic

universe u
variable {R : Type u} [CommRing R] {M N : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A split monomorphism induces a split monomorphism on Ext. -/
theorem depth_retract (I : Ideal R) (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (h : Function.LeftInverse g f) :
    I.depth (ModuleCat.of R N) ≤ I.depth (ModuleCat.of R M) := by
  let X := ModuleCat.of R (Shrink.{u} (R ⧸ I))
  have he : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 𝟙 _ := by
    rw [← ModuleCat.ofHom_comp, show g.comp f = LinearMap.id from LinearMap.ext h,
      ModuleCat.ofHom_id]
  unfold Ideal.depth ModuleCat.depth
  apply sSup_le
  intro k hk
  apply le_sSup
  intro i hi
  have : Subsingleton (Ext X (ModuleCat.of R N) i) := hk i hi
  have hsplit (a : Ext X (ModuleCat.of R M) i) :
      (a.comp (Ext.mk₀ (ModuleCat.ofHom f)) (add_zero i)).comp
        (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero i) = a := by
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, he, Ext.comp_mk₀_id]
  constructor
  intro a b
  rw [← hsplit a, ← hsplit b]
  congr 1
  exact Subsingleton.elim _ _

theorem localized_retract (S : Submonoid R) (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (LocalizedModule.map S g) (LocalizedModule.map S f) := by
  intro z
  induction z using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk, LocalizedModule.map_mk, h x]

theorem localBound_retract {I : Ideal R} {i : ℕ} (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (h : Function.LeftInverse g f) (hn : LocalBound I i (ModuleCat.of R N)) :
    LocalBound I i (ModuleCat.of R M) := by
  intro P _ hp
  exact le_trans (hn P hp) (depth_retract _ _ _ (localized_retract P.primeCompl f g h))

end Acyclic

namespace Chart.Row

open Acyclic
variable {n r : ℕ} (d : ℕ) (a b : Fin r) {I : Ideal (Coeff n)}

/-- Ideal-depth version of the criterion for replacement of one colour. -/
theorem products_acyclic
    (hoff : ExactOff (products n d a b).K (products n d a b).differential I)
    (hdepth : ∀ q ≤ n, Bound I q (ModuleCat.of _ (generated n (r+q) d))) :
    Conclusion (products n d a b).K (products n d a b).differential I (Bound I) := by
  apply System.acyclic _ hoff
  intro q hq
  exact le_trans (hdepth q hq) (depth_retract _ _ _ (retraction_inclusion n d a b q))

/-- Local-depth version of the criterion for replacement of one colour. -/
theorem products_acyclic_local
    (hoff : ExactOff (products n d a b).K (products n d a b).differential I)
    (hdepth : ∀ q ≤ n, LocalBound I q (ModuleCat.of _ (generated n (r+q) d))) :
    Conclusion (products n d a b).K (products n d a b).differential I (LocalBound I) := by
  apply System.acyclic_local _ hoff
  intro q hq
  exact localBound_retract _ _ (retraction_inclusion n d a b q) (hdepth q hq)

/-- Explicit sequences suffice to establish the required depth estimates. -/
theorem products_acyclic_regular
    (hoff : ExactOff (products n d a b).K (products n d a b).differential I)
    (hreg : ∀ q ≤ n, ∃ rs : List (Coeff n), q+1 ≤ rs.length ∧
      (∀ z ∈ rs, z ∈ I) ∧ RingTheory.Sequence.IsWeaklyRegular (generated n (r+q) d) rs) :
    Conclusion (products n d a b).K (products n d a b).differential I (Bound I) := by
  apply products_acyclic _ _ _ hoff
  intro q hq
  obtain ⟨rs,hlen,hmem,hr⟩ := hreg q hq
  exact le_trans (by exact_mod_cast hlen : ((q+1 : ℕ) : ℕ∞) ≤ rs.length)
    (depth_of_regular I (ModuleCat.of _ (generated n (r+q) d)) rs hmem hr)

end Chart.Row
end IsoComm
