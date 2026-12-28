import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Detecting morphisms out of a sheaf concentrated in an open chart

We do not require the target to be quasicoherent. If a section vanishes on
D(t) and multiplication by t is invertible on its cyclic module, the section
vanishes. This follows from separatedness for D(t) and D(1-at).
-/

noncomputable section
namespace IsoComm.V23.Detection
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
set_option maxHeartbeats 450000

variable {X : Scheme.{0}} (M : X.Modules) {U : X.Opens}

theorem section_kill (hU : IsAffineOpen U)
    (s : X.presheaf.obj (op U)) (z : M.presheaf.obj (op U)) (h : s • z = 0) :
    M.presheaf.map (homOfLE (X.basicOpen_le s)).op z = 0 := by
  let i := homOfLE (X.basicOpen_le s)
  have := hU.isLocalization_basicOpen s
  have hunit : IsUnit (X.presheaf.map i.op s) :=
    IsLocalization.map_units (X.presheaf.obj (op (X.basicOpen s)))
      (⟨s,Submonoid.mem_powers s⟩ : Submonoid.powers s)
  have hz : X.presheaf.map i.op s • M.presheaf.map i.op z = 0 := by
    rw [← M.map_smul,h,map_zero]
  obtain ⟨u,hu⟩ := hunit
  rw [← hu] at hz
  have hh := congrArg (fun x => (↑(u⁻¹) : X.presheaf.obj (op (X.basicOpen s))) • x) hz
  rw [← mul_smul,Units.inv_mul,one_smul,smul_zero] at hh
  exact hh

theorem section_detect (hU : IsAffineOpen U)
    (t : X.presheaf.obj (op U)) (z : M.presheaf.obj (op U))
    (h : ∃ a : X.presheaf.obj (op U), (1 - a * t) • z = 0)
    (hr : M.presheaf.map (homOfLE (X.basicOpen_le t)).op z = 0) : z = 0 := by
  obtain ⟨a,ha⟩ := h
  let s := 1 - a * t
  have hc : U ≤ X.basicOpen t ⊔ X.basicOpen s := by
    calc
      U = X.basicOpen (a*t+s) := by
        rw [show a*t+s=1 by dsimp only [s]; ring,X.basicOpen_one]
      _ ≤ X.basicOpen (a*t) ⊔ X.basicOpen s := X.basicOpen_add_le _ _
      _ ≤ _ := by rw [X.basicOpen_mul]; exact sup_le_sup_right inf_le_right _
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  exact F.eq_of_locally_eq₂ (homOfLE (X.basicOpen_le t)) (homOfLE (X.basicOpen_le s))
    hc z 0 (hr.trans (map_zero _).symm)
    ((section_kill M hU s z ha).trans (map_zero _).symm)

end IsoComm.V23.Detection

