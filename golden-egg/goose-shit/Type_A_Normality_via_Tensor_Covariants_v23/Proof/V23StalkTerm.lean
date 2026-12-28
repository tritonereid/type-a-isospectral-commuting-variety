import Proof.V23GermRing

/-! # The stalk complex and both operators on its terms -/

noncomputable section
namespace IsoComm.V23.Sheaves
open V19 V19.Hyper V19.Cx V19.Hilb V19.Hilb.External V19.Hilb.Compare
open AlgebraicGeometry CategoryTheory DerivedCategory
open scoped Classical IsoComm.V23.Affine
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 60000
variable {n m : ℕ} (p : PrimeSpectrum (R n m)) (d : ℕ)

abbrev sections (n m d : ℕ) : ModuleCat.{0} (R n m) :=
  ModuleCat.of _ (term n m d)

abbrev atTerm : AddCommGrpCat.{0} :=
  Affine.fiber (R := ring n m) p (sections n m d)

abbrev localRing := Loc p.asIdeal

scoped instance termAction : Module (localRing p) (atTerm p d) :=
  Affine.locAction (R := ring n m) p (sections n m d)

def readTerm : stalkTerm p.asIdeal d ≃ₗ[localRing p] atTerm p d :=
  Affine.localized (R := ring n m) p (sections n m d)

def dGerm : atTerm p d →ₗ[localRing p] atTerm p (d+1) :=
  Affine.linear (R := ring n m) p ((C n m).d d (d+1))

def sGerm (τ : Orderings m) : Module.End (localRing p) (atTerm p d) :=
  Affine.linear (R := ring n m) p ((permute n τ).map.f d)

def qGerm (f : R n m) : Module.End (localRing p) (atTerm p d) :=
  Affine.linear (R := ring n m) p ((Cx.multiply f).map.f d)

lemma readTerm_d (x : stalkTerm p.asIdeal d) :
    dGerm p d (readTerm p d x) =
      readTerm p (d+1) ((covCube n m).delta p.asIdeal.primeCompl d x) := by
  have h := Affine.localized_natural (R := ring n m) p ((C n m).d d (d+1)) x
  erw [Edge.cube_d (covCube n m) d] at h
  exact h

lemma readTerm_s (τ : Orderings m) (x : stalkTerm p.asIdeal d) :
    sGerm p d τ (readTerm p d x) = readTerm p d (stalkS p.asIdeal d τ x) :=
  Affine.localized_natural (R := ring n m) p ((permute n τ).map.f d) x

lemma readTerm_q (f : R n m) (x : stalkTerm p.asIdeal d) :
    qGerm p d f (readTerm p d x) = readTerm p d (stalkQ p.asIdeal d f x) :=
  Affine.localized_natural (R := ring n m) p ((Cx.multiply f).map.f d) x

theorem read_conjugate (τ : Orderings m) (j : Fin m) (h : Plane) (x : atTerm p d) :
    sGerm p d τ (qGerm p d (Evaluation.slot j h) (sGerm p d τ⁻¹ x)) =
      qGerm p d (Evaluation.slot (τ j) h) x := by
  obtain ⟨x,rfl⟩ := (readTerm p d).surjective x
  rw [readTerm_s,readTerm_q,readTerm_s,readTerm_q,Last.conjugation_stalk]

lemma d_exact (ha : (PrimeStratum p.asIdeal).rank = d+1) :
    Function.Exact (dGerm p d) (dGerm p (d+1)) := by
  intro x
  obtain ⟨x,rfl⟩ := (readTerm p (d+1)).surjective x
  rw [readTerm_d,map_eq_zero_iff _ (readTerm p (d+1+1)).injective,
    (Cx.lemma44 p.asIdeal d ha).2.1 x]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨readTerm p d y,readTerm_d _ _ _⟩
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := (readTerm p d).surjective y
    rw [readTerm_d] at hy
    exact ⟨y,(readTerm p (d+1)).injective hy⟩

end IsoComm.V23.Sheaves
