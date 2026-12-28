import Proof.V24BaseOpenOrdering
import Proof.V24SingleMarkMain

/-!
# The universal ideal factors on the ordered scheme

On the preimage of the no-incidence open every product of pulled-back
universal ideals is the unit ideal. The comparison map here is the
actual product inclusion into the structure sheaf. Over the mixed
patch all factors except the marked spectator can be removed.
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
open V19.Hilb.Glued V19.Hilb.Geometric

abbrev above (W : (Parts.space n m).Opens) := pr₂ n m ⁻¹ᵁ W

variable {W : (Parts.space n m).Opens} {D E : Finset (Fin n)}
    {i : Fin n} {k : Fin m}

lemma clear_open (h : W ≤ clear n m) : W ≤ SingleMark.firstOpen m ∅ := by
  intro p hp
  apply (SingleMark.mem_firstOpen p).mpr
  intro j hj
  obtain ⟨l,he⟩ := ((pattern p).swap.mem_hits _).mp hj
  exact ((mem_clear p).mp (h hp) l j he).elim

lemma isolated_open (h : W ≤ isolated k i) : W ≤ SingleMark.firstOpen m {i} := by
  intro p hp
  apply (SingleMark.mem_firstOpen p).mpr
  intro j hj
  obtain ⟨l,he⟩ := ((pattern p).swap.mem_hits _).mp hj
  exact Finset.mem_singleton.mpr (((mem_isolated p k i).mp (h hp) l j he).2)

theorem unit_factors (h : E ⊆ Dᶜ) (hW : W ≤ SingleMark.firstOpen m D) :
    IsIso ((restrictFunctor (above W).ι).map (SingleMark.includeIntoRing m E)) := by
  rw [SingleMark.includeIntoRing,Functor.map_comp]
  have := SingleMark.on_open (above W) (SingleMark.multMap m E)
    fun x hx => SingleMark.mult_at_stalk h x (hW hx)
  infer_instance

theorem unit_clear (h : W ≤ clear n m) (E : Finset (Fin n)) :
    IsIso ((restrictFunctor (above W).ι).map (SingleMark.includeIntoRing m E)) :=
  unit_factors (by simp : E ⊆ (∅ : Finset (Fin n))ᶜ) (clear_open h)

theorem unit_others (h : W ≤ isolated k i) (E : Finset (Fin n)) (hi : i ∉ E) :
    IsIso ((restrictFunctor (above W).ι).map (SingleMark.includeIntoRing m E)) :=
  unit_factors (show E ⊆ ({i} : Finset (Fin n))ᶜ from fun _ hj =>
    Finset.mem_compl.mpr (fun he => hi ((Finset.mem_singleton.mp he) ▸ hj))) (isolated_open h)

theorem only_mark (h : W ≤ isolated k i) :
    IsIso ((restrictFunctor (above W).ι).map (SingleMark.dropMap m
      (Finset.subset_univ ({i} : Finset (Fin n))))) :=
  SingleMark.on_open _ _ fun x hx => SingleMark.drop_at_stalk _ x (isolated_open h hx)

def unit_product (n m : ℕ) :
    (Geometric.six n m).restrict (above (clear n m)).ι ≅
      SingleMark.structureModule (above (clear n m)).toScheme :=
  letI := unit_clear (W:=clear n m) le_rfl Finset.univ
  asIso ((restrictFunctor (above (clear n m)).ι).map (SingleMark.includeIntoRing m Finset.univ)) ≪≫
    restrictUnitIso (above (clear n m)).ι

def single_product (k : Fin m) (i : Fin n) :
    (Geometric.six n m).restrict (above (patch k i)).ι ≅
      (SingleMark.productSheaf m {i}).restrict (above (patch k i)).ι :=
  letI := only_mark (W:=patch k i) (k:=k) (i:=i) (inf_le_left.trans inf_le_left)
  asIso ((restrictFunctor (above (patch k i)).ι).map
    (SingleMark.dropMap m (Finset.subset_univ {i})))


end IsoComm.V23.BaseOpen
