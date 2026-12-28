import Proof.V19CovQuotPrincipal

/-!
# The categorical quotient of the ordered point space

On arbitrary schemes the quotient has the expected universal property.
An invariant morphism sends a whole orbit into a single affine open.
The closed orbit projection gives a principal neighbourhood on which
affine descent applies. These local factorizations glue uniquely.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Symmetric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
variable {n m : ℕ} {Y : Scheme.{0}} (f : Spec (.of (R n m)) ⟶ Y)
    (hf : ∀ σ, action n σ ≫ f = f)

def good (r : B n m) : Prop :=
  ∃ g, Descent.localCondition (Glued.quotient n m) f (principal r) g

include hf in
lemma neighborhood (x : PrimeSpectrum (B n m)) :
    ∃ r, good f r ∧ x ∈ Set.range (principal r) := by
  obtain ⟨p,hp⟩ := (Glued.quotient n m).surjective x
  let A := Y.affineOpenCover
  let i := A.idx (f p)
  have hi := A.covers (f p)
  let C := (f ⁻¹' Set.range (A.f i))ᶜ
  have hC : IsClosed C := ((A.f i).isOpenEmbedding.isOpen_range.preimage f.continuous).isClosed_compl
  let V : Set (PrimeSpectrum (B n m)) := (Glued.quotient n m '' C)ᶜ
  have hV : IsOpen V := (quotient_closed n m C hC).isOpen_compl
  have hx : x ∈ V := by
    rintro ⟨z,hz,ez⟩
    obtain ⟨σ,rfl⟩ := quotient_orbit p z (hp.trans ez.symm)
    apply hz
    change f (action n σ p) ∈ Set.range (A.f i)
    rw [← Scheme.Hom.comp_apply,hf]
    exact hi
  obtain ⟨_,⟨r,rfl⟩,hxr,hV'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hV
  have hr : r ≠ 0 := fun e =>
    (PrimeSpectrum.mem_basicOpen r x).mp hxr (e.symm ▸ x.asIdeal.zero_mem)
  refine ⟨r,principal_descent r hr f hf (A:=A.X i) (A.f i) ?_,(principal_range r x).mpr hxr⟩
  rintro _ ⟨t,rfl⟩
  let z : PrimeSpectrum (R n m) := principal r.val t
  have hz : z ∈ PrimeSpectrum.basicOpen r.val :=
    (principal_range r.val z).mp (Set.mem_range_self _)
  have he : Glued.quotient n m z ∈ V := hV' hz
  by_contra h
  exact he ⟨z,h,rfl⟩

def principalCover (hf : ∀ σ, action n σ ≫ f = f) : (Glued.symmetric n m).OpenCover where
  I₀ := {r // good f r}
  X r := Spec (.of (Localization.Away r.val))
  f r := principal r.val
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_,fun i => principal_open _⟩
    obtain ⟨r,hr,t,e⟩ := neighborhood f hf x
    exact ⟨⟨r,hr⟩,t,e⟩

include hf in
theorem categorical_quotient :
    ∃! g : Glued.symmetric n m ⟶ Y, Glued.quotient n m ≫ g = f := by
  apply Descent.descend _ _ (principalCover f hf)
  intro i
  change {r // good f r} at i
  exact i.property

end IsoComm.V19.Hilb.Symmetric
