import Proof.V24TautRemove
import Proof.V24TautCanonical
import Proof.V24TautZero

/-!
# Vanishing and degree zero for every marked face

The induction is on the number of marks, with the full ambient set of
spectators fixed. It includes the empty face, the completely marked
face, and every intermediate number of free coordinates.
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

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem induction_step (n : ℕ) [NeZero n] (D : Finset (Fin m))
    (ih : ∀ E : Finset (Fin m), E.card < D.card → (columns n m).Acyclic E) :
    (columns n m).Acyclic D := by
  have hf : QuasiIso (columns n m).inclusion := total_quasiIso n m
  constructor
  · apply remove_bottom
    intro x hx
    exact (columns n m).isolated_bottom hf D ih (factor n D • x)
      (show (column n D).d 1 (factor n D • x) = 0 by rw [map_smul,hx,smul_zero]) (isolated x)
  · intro j
    apply remove_positive
    intro x hx
    exact (columns n m).isolated_positive hf D ih (factor n D • x)
      (show (column n D).d (j+2) (factor n D • x) = 0 by rw [map_smul,hx,smul_zero]) (isolated x)

theorem vanishing (n : ℕ) (D : Finset (Fin m)) : (columns n m).Acyclic D := by
  by_cases h : n = 0
  · subst n
    exact length_zero D
  have : NeZero n := ⟨h⟩
  suffices ∀ k, ∀ E : Finset (Fin m), E.card = k → (columns n m).Acyclic E from this _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro E he
    exact induction_step n E (fun F hF => ih F.card (by omega) F rfl)

theorem positive_acyclic (n : ℕ) (D : Finset (Fin m)) (j : ℕ)
    (x : (column n D).Term (j+2)) (hx : (column n D).d (j+2) x = 0) :
    ∃ y, (column n D).d (j+1) y = x :=
  (vanishing n D).positive j x hx

theorem pull_injective (n : ℕ) (D : Finset (Fin m)) : Function.Injective (pull n D) := by
  obtain ⟨S⟩ := chart_vertex n m
  exact fun _ _ h => graphPull_injective S.val D (congrFun h S)

theorem pull_exact (n : ℕ) (D : Finset (Fin m)) :
    Function.Exact (pull n D) ((column n D).d 1) := by
  intro x
  refine ⟨(vanishing n D).kernel x,?_⟩
  rintro ⟨p,rfl⟩
  exact pull_closed p

def kernelEquiv (n : ℕ) (D : Finset (Fin m)) :
    PolyFace n D ≃ₗ[R n m] LinearMap.ker ((column n D).d 1) :=
  LinearEquiv.ofBijective ((pull n D).codRestrict _ pull_closed)
    ⟨fun _ _ h => pull_injective n D (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨p,hp⟩ := (vanishing n D).kernel x hx
      exact ⟨p,Subtype.ext hp⟩⟩

theorem kernel_value (p : R n m) (D : Finset (Fin m)) (S : Cell (count m n) 1) :
    (kernelEquiv n D (polyPack n D p)).val S = mk D (inc S.val (exchange n m p)) := rfl

end IsoComm.V23.Taut
