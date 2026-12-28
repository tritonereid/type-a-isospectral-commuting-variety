import Proof.V23Strata
import Proof.V23Sheaves
import Proof.V19SymmLocal
import Proof.V19CxCovZero

/-!
# Opens in the base step of Proposition 5.1

All separation conditions are tested on pairs of residue classes,
so these are statements about all scheme points. Two auxiliary
opens permit arbitrary coincidences within each of the two lists.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
variable {n m : ℕ}
open MvPolynomial TopologicalSpace

abbrev Point (n m : ℕ) := PrimeSpectrum (R n m)
abbrev pattern (x : Point n m) := PrimeStratum x.asIdeal

def apart (a b : Label n m) : (Parts.space n m).Opens :=
  PrimeSpectrum.basicOpen (X (varX a) - X (varX b)) ⊔
  PrimeSpectrum.basicOpen (X (varY a) - X (varY b))

theorem mem_apart (x : Point n m) (a b : Label n m) :
    x ∈ apart a b ↔ residue x.asIdeal a ≠ residue x.asIdeal b := by
  change x ∈ (PrimeSpectrum.basicOpen _ ⊔ PrimeSpectrum.basicOpen _ :
    Opens (PrimeSpectrum (R n m))) ↔ _
  rw [Opens.mem_sup, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_basicOpen,
    ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    map_sub, map_sub, sub_eq_zero, sub_eq_zero]
  simp only [residue, ne_eq, Prod.mk.injEq, not_and_or]

section
variable {I J : Type} [Finite I] [Finite J]
    (f : I → Label n m) (g : J → Label n m) (P : I → J → Prop)

def exceptions : (Parts.space n m).Opens :=
  ⨅ i, ⨅ j, if P i j then ⊤ else apart (f i) (g j)

lemma mem_all {T : Type} [TopologicalSpace T] (x : T) (U : I → Opens T) :
    x ∈ ⨅ i, U i ↔ ∀ i, x ∈ U i := by
  change x ∈ ((↑(⨅ i, U i)) : Set T) ↔ _
  rw [Opens.coe_iInf, Set.mem_iInter]
  rfl

theorem mem_exceptions (x : Point n m) :
    x ∈ exceptions f g P ↔
      ∀ i j, residue x.asIdeal (f i) = residue x.asIdeal (g j) → P i j := by
  rw [exceptions,mem_all]
  refine forall_congr' (fun i => ?_)
  rw [mem_all]
  refine forall_congr' (fun j => ?_)
  by_cases h : P i j
  · simp [h]
  · simp [h]
    exact mem_apart x _ _

end

/-- No ordered point coincides with a spectator. -/
abbrev clear (n m : ℕ) : (Parts.space n m).Opens :=
  exceptions Sum.inr Sum.inl (fun _ _ => False)

/-- Of the mixed equalities, only the specified one is permitted. -/
abbrev isolated (k : Fin m) (i : Fin n) : (Parts.space n m).Opens :=
  exceptions Sum.inr Sum.inl (fun l j => l = k ∧ j = i)

/-- The open used in the one-diagonal calculation of the paper. -/
abbrev patch (k : Fin m) (i : Fin n) : (Parts.space n m).Opens :=
  isolated k i ⊓ exceptions Sum.inl Sum.inl Eq ⊓ exceptions Sum.inr Sum.inr Eq

theorem mem_clear (x : Point n m) :
    x ∈ clear n m ↔ ∀ k i, (pattern x).p k ≠ (pattern x).z i :=
  mem_exceptions _ _ _ x

theorem mem_isolated (x : Point n m) (k : Fin m) (i : Fin n) :
    x ∈ isolated k i ↔ ∀ l j, (pattern x).p l = (pattern x).z j → l = k ∧ j = i :=
  mem_exceptions _ _ _ x

theorem mem_patch (x : Point n m) (k : Fin m) (i : Fin n) :
    x ∈ patch k i ↔ x ∈ isolated k i ∧
      Function.Injective (pattern x).z ∧ Function.Injective (pattern x).p := by
  rw [patch, Opens.mem_inf, Opens.mem_inf, mem_exceptions Sum.inl Sum.inl,
    mem_exceptions Sum.inr Sum.inr, and_assoc]
  exact and_congr_right fun _ => ⟨fun h => ⟨fun _ _ => h.1 _ _,fun _ _ => h.2 _ _⟩,
    fun h => ⟨fun _ _ he => h.1 he,fun _ _ he => h.2 he⟩⟩


end IsoComm.V23.BaseOpen
