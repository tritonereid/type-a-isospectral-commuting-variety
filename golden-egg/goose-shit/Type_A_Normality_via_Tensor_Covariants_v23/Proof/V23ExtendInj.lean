import Proof.V23BasicExtend
import Proof.V19CxFlasque
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! # The associated sheaf of an injective module is flasque on a Noetherian affine -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {R : CommRingCat.{0}} [IsNoetherianRing R] (M : ModuleCat.{0} R) [Injective M]

open TopologicalSpace

lemma extend_step (U : (Spec R).Opens) (r : R)
    (h : Function.Surjective (tilde.toOpen M U)) :
    Function.Surjective (tilde.toOpen M (basicOpen r ⊔ U)) := by
  intro x
  let W : (Spec R).Opens := basicOpen r ⊔ U
  let i : U ≤ W := le_sup_right
  let j : basicOpen r ≤ W := le_sup_left
  obtain ⟨a,ha⟩ := h (res M i x)
  let z := x - tilde.toOpen M W a
  have hz (p : PrimeSpectrum R) (hp : p ∈ U) : germ M W p (i hp) z = 0 := by
    dsimp only [z]
    rw [map_sub,germ_global,← germ_res M i x p hp,← ha,germ_global,sub_self]
  obtain ⟨b,hb,hb'⟩ := basic_extend M U r (res M j z) (fun p hp hpr => by
    rw [germ_res]
    exact hz p hp)
  have e : z = tilde.toOpen M W b := by
    rw [← sub_eq_zero,section_zero]
    intro p hp
    rw [map_sub,germ_global,sub_eq_zero]
    rcases hp with hpr|hpu
    · rw [← germ_res M j z p hpr,← hb,germ_global]
    · rw [hz p hpu,← germ_global M U b p hpu,hb',map_zero]
  exact ⟨b+a,by rw [map_add,← e]; exact sub_add_cancel _ _⟩

lemma extend_injective (U : (Spec R).Opens) : Function.Surjective (tilde.toOpen M U) := by
  let V : Opens (PrimeSpectrum R) := U
  obtain ⟨S,hS,hf,he⟩ := isBasis_basic_opens.exists_finite_of_isCompact
    (U := V) (NoetherianSpace.isCompact _)
  change Function.Surjective (tilde.toOpen M V)
  rw [he]
  clear he
  induction S, hf using Set.Finite.induction_on with
  | empty =>
    rw [sSup_empty]
    intro x
    exact ⟨0,by rw [map_zero,eq_comm,section_zero];exact fun _ hp => False.elim hp⟩
  | @insert W S _ _ ih =>
    obtain ⟨r,rfl⟩ := hS (Set.mem_insert W S)
    rw [sSup_insert]
    exact extend_step M _ _ (ih (Set.Subset.trans (Set.subset_insert _ _) hS))

theorem tilde_flasque : V19.Cech.Direct.Flasque (tilde M) := by
  intro U V e x
  obtain ⟨a,ha⟩ := extend_injective M U x
  exact ⟨tilde.toOpen M V a,ha⟩

end IsoComm.V23.Support
