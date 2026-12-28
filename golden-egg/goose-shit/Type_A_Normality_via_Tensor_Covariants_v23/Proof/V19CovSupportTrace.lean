import Proof.V19CovSupportLocal
import Proof.V19FixedH
import Proof.V19CxLemma42
import Proof.V19CxLemma44

/-!
# Exactness and traces on stalks

Use the same localized-cycle argument for the cube grading and for the
ordinary Čech grading. The trace through a locally exact retract sends
every local cycle to a boundary.
-/

noncomputable section
namespace IsoComm.V19.Edge
open Cx CategoryTheory Hyper Hilb
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {n m t : ℕ} {i : ℕ} {S : Submonoid A}

lemma loc_id {M : Type} [AddCommGroup M] [Module A M] (x : LocalizedModule S M) :
    LocalizedModule.map S (LinearMap.id (R := A)) x = x := by
  induction x using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk, LinearMap.id_apply]

lemma cube_d (X : Cube A t) (a : ℕ) :
    (X.complex.d a (a+1)).hom = X.d a := by
  dsimp only [Cube.complex,CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

lemma cover_d (X : Cech.Cover A M t) (a : ℕ) :
    (X.complex.d a (a+1)).hom = X.cube.d (a+1) := by
  dsimp only [Cech.Cover.complex,CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

lemma cube_avoid {X : Cube A t} (p : PrimeSpectrum A)
    (h : Function.Exact (X.delta p.asIdeal.primeCompl i)
      (X.delta p.asIdeal.primeCompl (i+1))) :
    p ∉ Module.support A (Hyper.H X.complex (i+1)) := by
  apply H_avoid
  intro x hx
  erw [cube_d X (i+1)] at hx
  erw [cube_d X i]
  change ∃ y, X.delta p.asIdeal.primeCompl i y =
    LocalizedModule.map p.asIdeal.primeCompl LinearMap.id x
  rw [loc_id]
  exact (h x).mp hx

lemma cover_avoid {X : Cech.Cover A M t} (p : PrimeSpectrum A)
    (hi : 0 < i) (h : Subsingleton (X.H p.asIdeal.primeCompl i)) :
    p ∉ Module.support A (Hyper.H X.complex i) := by
  cases i with
  | zero => omega
  | succ i =>
    apply H_avoid
    intro x hx
    erw [cover_d X (i+1)] at hx
    erw [cover_d X i]
    change ∃ y, X.cube.delta p.asIdeal.primeCompl (i+1) y =
      LocalizedModule.map p.asIdeal.primeCompl LinearMap.id x
    rw [loc_id]
    exact ((X.cube.exact_iff _ _).mpr h x).mp hx

lemma trace_bounds {X Y : Cube (R n m) t} (f : X.Hom Y) (g : Y.Hom X)
    (S : Submonoid (R n m)) (i : ℕ) (u : Orderings m → X.Hom X)
    (hu : ∀ x, g.loc S (i+1) (f.loc S (i+1) x) =
      algebraMap (R n m) (Localization S) (weigh n m) • ∑ τ, (u τ).loc S (i+1) x)
    (h : Function.Exact (Y.delta S i) (Y.delta S (i+1)))
    (x : X.Local S (i+1)) (hx : X.delta S (i+1) x = 0) :
    ∃ y, X.delta S i y = LocalizedModule.map S (∑ τ, (u τ).degree (i+1)) x := by
  obtain ⟨z,hz⟩ := (h (f.loc S (i+1) x)).mp (by rw [Cube.Hom.loc_comm,hx,map_zero])
  refine ⟨algebraMap (R n m) (Localization S) (Fintype.card (Orderings m)) • g.loc S i z, ?_⟩
  rw [map_smul,Cube.Hom.loc_comm,hz,hu,smul_smul,← map_mul,mul_comm,weigh_mul,map_one,one_smul,
    map_sum,LinearMap.sum_apply]

lemma cube_trace {X Y : Cube (R n m) t} (f : X.Hom Y) (g : Y.Hom X)
    (p : PrimeSpectrum (R n m)) (i : ℕ) (u : Orderings m → X.Hom X)
    (hu : ∀ x, g.loc p.asIdeal.primeCompl (i+1) (f.loc p.asIdeal.primeCompl (i+1) x) =
      algebraMap (R n m) (Localization p.asIdeal.primeCompl) (weigh n m) •
        ∑ τ, (u τ).loc p.asIdeal.primeCompl (i+1) x)
    (h : Function.Exact (Y.delta p.asIdeal.primeCompl i) (Y.delta p.asIdeal.primeCompl (i+1))) :
    p ∉ Module.support (R n m) (LinearMap.range (Hmap (∑ τ, (u τ).map) (i+1)).hom) := by
  apply range_avoid
  rw [sum_f]
  intro x hx
  erw [cube_d X (i+1)] at hx
  erw [cube_d X i]
  rw [ModuleCat.hom_sum]
  exact trace_bounds f g p.asIdeal.primeCompl i u hu h x hx

lemma cover_trace {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module (R n m) M] [Module (R n m) N]
    {X : Cech.Cover (R n m) M t} {Y : Cech.Cover (R n m) N t}
    (f : X.cube.Hom Y.cube) (g : Y.cube.Hom X.cube)
    (p : PrimeSpectrum (R n m)) (i : ℕ) (hi : 0 < i) (u : Orderings m → X.cube.Hom X.cube)
    (hu : ∀ x, g.loc p.asIdeal.primeCompl (i+1) (f.loc p.asIdeal.primeCompl (i+1) x) =
      algebraMap (R n m) (Localization p.asIdeal.primeCompl) (weigh n m) •
        ∑ τ, (u τ).loc p.asIdeal.primeCompl (i+1) x)
    (h : Subsingleton (Y.H p.asIdeal.primeCompl i)) :
    p ∉ Module.support (R n m)
      (LinearMap.range (Hmap (∑ τ, Cech.cochainMap (u τ)) i).hom) := by
  cases i with
  | zero => omega
  | succ i =>
    apply range_avoid
    rw [sum_f]
    intro x hx
    erw [cover_d X (i+1)] at hx
    erw [cover_d X i]
    rw [ModuleCat.hom_sum]
    exact trace_bounds f g p.asIdeal.primeCompl (i+1) u hu
      ((Y.cube.exact_iff _ _).mpr h) x hx

end IsoComm.V19.Edge
