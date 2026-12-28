import Proof.V23Sections

/-! # From ideal-power torsion to support on a neighborhood -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper TopCat StructureSheaf PrimeSpectrum
open scoped IsoComm.V23.Affine Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] HasDerivedCategory.standard
variable {R : CommRingCat.{0}} (J : Ideal R) (M : ModuleCat.{0} R) (p : PrimeSpectrum R)

lemma shrink_zero {U : (Spec R).Opens} (hp : p ∈ U) (x : Sec M U)
    (h : germ M U p hp x = 0) :
    ∃ (V : (Spec R).Opens) (_ : p ∈ V) (hV : V ≤ U), res M hV x = 0 := by
  have he := h.trans (map_zero (germ M U p hp)).symm
  obtain ⟨V,hV,a,b,hx⟩ := (tilde M).presheaf.germ_eq p hp hp x 0 he
  exact ⟨V,hV,leOfHom a,hx.trans (map_zero (res M (leOfHom b)).hom)⟩

lemma simultaneous {U : (Spec R).Opens} (hp : p ∈ U) (x : Sec M U) (S : Finset R)
    (h : ∀ r ∈ S, r • germ M U p hp x = 0) :
    ∃ (V : (Spec R).Opens) (_ : p ∈ V) (hV : V ≤ U), ∀ r ∈ S, r • res M hV x = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨U,hp,le_rfl,fun r hr => (Finset.notMem_empty r hr).elim⟩
  | @insert r S _ ih =>
    obtain ⟨V,hV,iV,hx⟩ := ih fun r hr => h r (Finset.mem_insert_of_mem hr)
    obtain ⟨W,hW,iW,hy⟩ := shrink_zero M p hp (r • x) (by rw [map_smul];exact h r (by simp))
    refine ⟨V ⊓ W,⟨hV,hW⟩,inf_le_left.trans iV,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|hr
    · have hh := congrArg (res M (show V ⊓ W ≤ W from inf_le_right)) hy
      rw [map_smul,map_smul,map_zero] at hh
      exact hh
    · have hh := congrArg (res M (show V ⊓ W ≤ V from inf_le_left)) (hx a hr)
      rw [map_smul,map_zero] at hh
      exact hh

lemma torsion_support [IsNoetherianRing R] (y : Affine.fiber p M)
    (hy : y ∈ localTorsion J M p) : hasSupport J M p y := by
  obtain ⟨k,hk⟩ := (local_member J M p y).mp hy
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian (J ^ k)
  change Ideal.span (S : Set R) = J ^ k at hS
  obtain ⟨U,hp,x,rfl⟩ := Presheaf.exists_germ_eq (tilde M).presheaf y
  obtain ⟨V,hV,i,h⟩ := simultaneous M p hp x S (fun r hr => hk r (by
    rw [← hS]
    exact Ideal.subset_span hr))
  refine ⟨V,hV,res M i x, germ_res M i x p hV, (section_zero _ _ _).mpr ?_⟩
  intro q hq
  obtain ⟨hqV,hqJ⟩ := hq
  change ¬ J ≤ q.asIdeal at hqJ
  have hu : ¬ (S : Set R) ⊆ q.asIdeal := by
    intro h
    have ht := (Ideal.span_le.mpr h)
    rw [hS] at ht
    exact hqJ fun a ha => q.isPrime.mem_of_pow_mem k (ht (Ideal.pow_mem_pow ha _))
  obtain ⟨r,hr,hr'⟩ := Set.not_subset.mp hu
  rw [germ_res]
  apply (germ_unit M q r hr' _).mp
  rw [← map_smul,h _ hr,map_zero]

/-- The stalk of the kernel of restriction consists precisely of the
elements annihilated by some power of the extended ideal. The statement
holds for all modules on a Noetherian affine scheme. -/
theorem sections_with_support [IsNoetherianRing R] (y : Affine.fiber p M) :
    hasSupport J M p y ↔ y ∈ localTorsion J M p :=
  ⟨hasSupport_torsion J M p y,torsion_support J M p y⟩

end IsoComm.V23.Support
