import Proof.V24SingleMarkRestriction

/-!
# The first coordinate order in Lemma 4.7

Here the auxiliary coordinates precede the Hilbert scheme coordinates.
The two polynomial realizations of the reduced diagonal ideal are
identified by exchanging the two coordinate blocks.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

open DerivedCategory CategoryTheory.Pretriangulated
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 530000


theorem exchange_mem (p : R n m) (i : Fin m) :
    exchange n m p ∈ supportIdeal n {i} ↔ p ∈ graphIdeal n {i} := by
  rw [mem_supportIdeal,mem_graphIdeal]
  simp only [Finset.mem_singleton,forall_eq,← exchange_ev,
    map_eq_zero_iff _ (exchange n m).injective]
  constructor
  · intro h c hc
    obtain ⟨k,rfl⟩ := only_label hc
    exact h k
  · exact fun h k => h _ (valid_label i k)

theorem support_mem (p : R m n) (i : Fin m) :
    p ∈ supportIdeal n {i} ↔ exchange m n p ∈ graphIdeal n {i} := by
  rw [← exchange_mem]
  change _ ↔ exchange n m ((exchange n m).symm p) ∈ _
  rw [AlgEquiv.apply_symm_apply]

abbrev reverseRing (n m : ℕ) : targetRing m n ⟶ targetRing n m :=
  CommRingCat.ofHom (switch m n).toRingHom

def transportIdeal {B C : Type} [CommRing B] [CommRing C] (e : B ≃+* C)
    (I : Ideal B) (J : Ideal C) (h : ∀ x, x ∈ I ↔ e x ∈ J) :
    I ≃ₗ[B] (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of C J) where
  toFun x := ⟨e x.val,(h x.val).mp x.property⟩
  invFun y := ⟨e.symm y.val,(h _).mpr (by rw [RingEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' a x := Subtype.ext (map_mul e a x.val)

def equivalentIdeal (n : ℕ) (i : Fin m) :
    supportIdeal n {i} ≃ₗ[R m n] (ModuleCat.restrictScalars (reverseRing n m).hom).obj
      (ModuleCat.of (R n m) (graphIdeal n {i})) :=
  transportIdeal (switch m n) (supportIdeal n {i}) (graphIdeal n {i})
    (fun p => support_mem p i)

abbrev firstIdeal (n : ℕ) (i : Fin m) :=
  (tilde.functor (targetRing m n)).obj (ModuleCat.of (R m n) (supportIdeal n {i}))

def firstIdealIso (n : ℕ) (i : Fin m) :
    firstIdeal n i ≅ (Scheme.Modules.pushforward (Sheaves.switchIso n m).inv).obj
      (diagonalIdeal n i) :=
  (tilde.functor (targetRing m n)).mapIso (equivalentIdeal n i).toModuleIso ≪≫
    (Swap.tildeIso (reverseRing n m)).app (ModuleCat.of (R n m) (graphIdeal n {i}))

abbrev firstOpen (n : ℕ) (D : Finset (Fin m)) :=
  (Sheaves.switchIso n m).hom ⁻¹ᵁ awayFromOthers n D

theorem mem_firstOpen (p : PrimeSpectrum (R m n)) :
    p ∈ firstOpen n D ↔ (PrimeStratum p.asIdeal).swap.hits ⊆ D := by
  change Reindex.move (switch m n) p ∈ awayFromOthers n D ↔ _
  rw [mem_away]
  suffices (PrimeStratum (Reindex.move (switch m n) p).asIdeal).hits =
      (PrimeStratum p.asIdeal).swap.hits by rw [this]
  ext j
  rw [Stratum.mem_hits,Stratum.mem_hits]
  exact exists_congr fun k => Symmetric.move_label p (.inl k) (.inr j)


end IsoComm.V23.SingleMark
