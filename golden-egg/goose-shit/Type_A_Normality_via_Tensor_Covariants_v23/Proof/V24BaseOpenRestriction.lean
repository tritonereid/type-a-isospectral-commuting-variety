import Proof.V24BaseOpenDenominator
import Proof.V24BaseOpenSheaf

/-!
# Local isomorphisms for the ordering coefficients

The same module of global degree-zero coefficients has two useful
descriptions on the open charts. It is free away from the incidence
locus and is a direct sum of copies of the diagonal ideal on an open
allowing just one mixed incidence.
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

variable (k : Fin m) (i : Fin n)

/-- The ideal of the full union of mixed diagonals is inside each factor. -/
def toIdeal : V n m →ₗ[R n m] IdealRow k i :=
  LinearMap.pi fun σ => ((LinearMap.proj σ).comp (component n m)).codRestrict (diag k i)
    (fun F => (mem_diag _ _).mpr (mem_union.mp (F σ).property k i))

lemma toIdeal_coeff (F : V n m) (σ : Orderings m) :
    (toIdeal k i F σ).val = (F σ).val := rfl

theorem toIdeal_inj : Function.Injective (toIdeal k i) :=
  fun _ _ h => funext fun σ => Subtype.ext (congrArg (fun f : diag k i => f.val) (congrFun h σ))

lemma component_inj (n m : ℕ) : Function.Injective (component n m) :=
  fun _ _ h => funext (fun σ => Subtype.ext (congrFun h σ))

variable (U : (Parts.space n m).Opens)

abbrev restrictTo := on (A:=Sheaves.ring n m) U
abbrev raw := (restrictTo U).obj (ModuleCat.of (R n m) (Raw n m))
abbrev unionRows := (restrictTo U).obj (ModuleCat.of (R n m) (V n m))
abbrev ideals := (restrictTo U).obj (ModuleCat.of (R n m) (IdealRow k i))
abbrev residues := (restrictTo U).obj (ModuleCat.of (R n m) (ResidueRow k i))
abbrev terms (d : ℕ) := (restrictTo U).obj ((C n m).X d)

def unionMap : unionRows U ⟶ raw U := (restrictTo U).map (ModuleCat.ofHom (component n m))
def idealMap : unionRows U ⟶ ideals k i U := (restrictTo U).map (ModuleCat.ofHom (toIdeal k i))
def readMap : terms U 1 ⟶ residues k i U := (restrictTo U).map (ModuleCat.ofHom (readOne k i))

theorem union_iso (h : U ≤ clear n m) : IsIso (unionMap U) := by
  apply iso_on
  intro x hx
  obtain ⟨b,hb,hg⟩ := denominator x
  refine ⟨b,hb,fun a ha => ?_,fun y => ?_⟩
  · have hz : a = 0 := component_inj n m (ha.trans (map_zero (component n m)).symm)
    rw [hz,smul_zero]
  · have hu := in_union hg (h hx)
    refine ⟨fun σ => ⟨b * y σ, ?_⟩,rfl⟩
    exact (unionIdeal n m).mul_mem_right _ hu

theorem ideal_iso (h : U ≤ isolated k i) : IsIso (idealMap k i U) := by
  apply iso_on
  intro x hx
  obtain ⟨b,hb,hg⟩ := denominator x
  refine ⟨b,hb,fun a ha => ?_,fun y => ?_⟩
  · have hz : a = 0 := toIdeal_inj k i (ha.trans (map_zero (toIdeal k i)).symm)
    rw [hz,smul_zero]
  · exact ⟨fun σ => ⟨b * (y σ).val,to_union hg (h hx) (y σ).property⟩,rfl⟩

theorem read_iso (h : U ≤ isolated k i) : IsIso (readMap k i U) := by
  apply iso_on
  intro x hx
  obtain ⟨b,hb,hg⟩ := denominator x
  exact ⟨b,hb,kill_kernel hg (h hx),fun y => readOne_surj k i (b • y)⟩

theorem vanishing (d : ℕ) (h : ∀ x : Point n m, x ∈ U → (pattern x).hits.card < d) :
    IsZero (terms U d) := by
  apply zero_on
  intro x hx
  obtain ⟨b,hb,hg⟩ := denominator x
  exact ⟨b,hb,kill_term hg (h x hx)⟩

theorem clear_vanishing (h : U ≤ clear n m) (d : ℕ) (hd : 0 < d) :
    IsZero (terms U d) :=
  vanishing U d fun _ hx => by rw [clear_hits (h hx),Finset.card_empty]; exact hd

theorem isolated_vanishing (h : U ≤ isolated k i) (d : ℕ) (hd : 1 < d) :
    IsZero (terms U d) :=
  vanishing U d fun _ hx => lt_of_le_of_lt (card_isolated (h hx)) hd

theorem first_vanishing (d : ℕ) (hd : 1 < d) :
    IsZero (terms (Parts.U n m 1) d) :=
  vanishing _ d fun x hx => lt_of_le_of_lt ((pattern x).hits_le.trans hx) hd


end IsoComm.V23.BaseOpen
