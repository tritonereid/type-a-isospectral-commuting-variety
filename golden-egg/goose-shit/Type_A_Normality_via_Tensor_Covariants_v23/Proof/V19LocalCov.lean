import Proof.V19TestDepth

/-!
# Local cohomology of the covariant complex

The estimates of Lemma 4.5 persist for arbitrary modules supported
on the diagonal. The derived-category calculation is made over the
actual local ring at each point of the open stratum.
-/

noncomputable section
namespace IsoComm.V19.Stratum
open Chart.Row Depth Cx Coloring TensorProduct Hyper CategoryTheory.Limits
open scoped Classical
variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)
    (x : Ambient n m) (hx : x ∈ s.locus)

include hx in
theorem cov_test (d : ℕ) (N : ModuleCat.{0} (Localization.AtPrime x.asIdeal))
    (hN : s.stalkIdeal x.asIdeal ≤
      (Module.annihilator (Localization.AtPrime x.asIdeal) N).radical) :
    (s.bound d : ℕ∞) ≤ N.depth (loc x.asIdeal (term n m d)) := by
  have : ∀ E : Cell m d, Module.Flat (Y n) (cov n E.val.card) := fun _ => cov_flat n _
  apply s.term_test x.asIdeal N (I:=fun E : Cell m d => Choice E.val)
    (M:=fun E => ↥(cov n E.val.card)) _ (fun E => decomp (D:=E.val) (cov_generated n E.val.card)) hN
  exact (show (PrimeStratum x.asIdeal).diagonal = s.diagonal from hx).le

include hx in
theorem cov_lower :
    LowerBound (s.stalkIdeal x.asIdeal) s.rank
      (image (stalk x.asIdeal (covCube n m).complex)) := by
  apply lower_of_depth
  intro N hN j _
  exact le_trans (Nat.cast_le.mpr s.le_bound) (s.cov_test x hx j N hN)

include hx in
theorem cov_localH (a : ℤ) (ha : a < s.rank) :
    IsZero (localH (s.stalkIdeal x.asIdeal) a
      (image (stalk x.asIdeal (covCube n m).complex))) :=
  (s.cov_lower x hx).vanish a ha

end IsoComm.V19.Stratum

