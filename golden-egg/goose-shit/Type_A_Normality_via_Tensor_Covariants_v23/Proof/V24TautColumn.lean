import Proof.V24TautAcyclic
import Proof.V24TautQuasi

/-!
# The natural quasi-isomorphism of marked Čech complexes

All singleton maps and all maps adding several marks at once are
restrictions of the same ambient polynomial. These statements concern
actual cochain maps before passage to the derived category.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

open CategoryTheory HomologicalComplex V19.Cech.Direct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev faceModule (n : ℕ) (D : Finset (Fin m)) : ModuleCat.{0} (R n m) :=
  ModuleCat.of _ (PolyFace n D)

abbrev faceComplex (n : ℕ) (D : Finset (Fin m)) :=
  (CochainComplex.single₀ _).obj (faceModule n D)

abbrev markedComplex (n : ℕ) (D : Finset (Fin m)) := ordinary (column n D)

def compare (n : ℕ) (D : Finset (Fin m)) :
    faceComplex n D ⟶ markedComplex n D :=
  augment (X := column n D) (M := faceModule n D) (pull n D) pull_closed

lemma compare_zero (n : ℕ) (D : Finset (Fin m)) :
    (compare n D).f 0 = ModuleCat.ofHom (pull n D) := augment_zero _ _

theorem compare_value (p : R n m) (D : Finset (Fin m)) (S : Cell (count m n) 1) :
    (compare n D).f 0 (polyPack n D p) S = mk D (inc S.val (exchange n m p)) := by
  rw [compare_zero]
  rfl

instance compare_quasiIso (n : ℕ) (D : Finset (Fin m)) : QuasiIso (compare n D) :=
  augment_quasiIso (X := column n D) (M := faceModule n D)
    (pull n D) pull_closed (pull_injective n D) (pull_exact n D) (positive_acyclic n D)

def inclusion (n : ℕ) (h : D ⊆ E) : (column n D).Hom (column n E) where
  app S := restrictD S h
  natural g x := commute g h x

def addMarks (n : ℕ) (h : D ⊆ E) : markedComplex n D ⟶ markedComplex n E :=
  ordinaryMap (inclusion n h)

def restriction (n : ℕ) (h : D ⊆ E) : faceModule n D ⟶ faceModule n E :=
  ModuleCat.ofHom (polyMap n h)

lemma restriction_poly (h : D ⊆ E) (p : R n m) :
    restriction n h (polyPack n D p) = polyPack n E p := rfl

theorem compare_comm (n : ℕ) (h : D ⊆ E) :
    (CochainComplex.single₀ _).map (restriction n h) ≫ compare n E =
      compare n D ≫ addMarks n h := by
  apply from_single_hom_ext
  rw [comp_f,comp_f,CochainComplex.single₀_map_f_zero,compare_zero,compare_zero]
  apply ModuleCat.hom_ext
  ext p : 1
  funext S
  exact (graphPull_restrictD S.val h p).symm

theorem add_mark (n : ℕ) (D : Finset (Fin m)) (k : Fin m) :
    (CochainComplex.single₀ _).map (restriction n (Finset.subset_insert k D)) ≫
      compare n (insert k D) = compare n D ≫ addMarks n (Finset.subset_insert k D) :=
  compare_comm n _

end IsoComm.V23.Taut
