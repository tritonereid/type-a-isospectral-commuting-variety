import Proof.V19McKay

/-!
# Lemma 3.6, the dual Procesi side

Evaluation at one is a split projection of Čech complexes. Its reverse is
the normalized sum over all orderings. The other composite is precisely
the Reynolds endomorphism and this identifies the invariant subcomplex,
including the differentials.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Cech Coloring Equiv
open scoped Classical

variable {n m : ℕ} {J : Finset (Fin n)}

theorem moment_one_transfer (x : K n m) : moment 1 (transfer n m x) = x := by
  rw [moment_apply,applyOp_one]
  simp only [transfer_apply,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul (R n m),smul_smul,mul_comm _ (weigh n m),weigh_mul,one_smul]

theorem transfer_moment_one (F : Op n m) :
    transfer n m (moment 1 F) = weigh n m • ∑ τ, opS n τ F := by
  funext σ
  rw [transfer_apply,Pi.smul_apply,Finset.sum_apply,moment_apply,applyOp_one]
  exact congrArg (weigh n m • ·) (Equiv.sum_comp (Equiv.mulLeft σ) F).symm

theorem right_inverse (a : ℕ) (x : (plain m J).cube.Term a) :
    (atOne m J).degree a ((liftOne m J).degree a x) = x := by
  funext D
  apply Subtype.ext
  exact moment_one_transfer _

theorem trace_proj (a : ℕ) (x : (twist m J).cube.Term a) :
    (liftOne m J).degree a ((atOne m J).degree a x) =
      weigh n m • ∑ τ, (inputS J τ).degree a x := by
  funext D
  rw [Pi.smul_apply,Finset.sum_apply]
  apply Subtype.ext
  let y : Orderings m → ↥((twist m J).part D.val) := fun τ => (inputS J τ).degree a x D
  change transfer n m (moment 1 (x D).val) =
    (weigh n m • (∑ τ, y τ) : ↥((twist m J).part D.val)).val
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sum]
  exact transfer_moment_one _

theorem invariant_lift (a : ℕ) (τ : Orderings m) (x : (plain m J).cube.Term a) :
    (inputS J τ).degree a ((liftOne m J).degree a x) = (liftOne m J).degree a x := by
  funext D
  rfl

theorem eval_input (a : ℕ) (p : R n m) (x : (twist m J).cube.Term a) :
    (atOne m J).degree a ((inputQ J p).degree a x) = (evaluation J p).degree a x := by
  funext D
  apply Subtype.ext
  exact (apply_pre _ _ _).trans (congrArg _ (mul_one _))

def fixedTerm (m : ℕ) (J : Finset (Fin n)) (a : ℕ) :
    Submodule (R n m) ((twist m J).cube.Term a) where
  carrier := {x | ∀ τ, (inputS J τ).degree a x = x}
  zero_mem' _ := map_zero _
  add_mem' := fun hx hy τ => by rw [map_add,hx τ,hy τ]
  smul_mem' := fun c _ hx τ => by rw [map_smul,hx τ]

def fixedEquiv (m : ℕ) (J : Finset (Fin n)) (a : ℕ) :
    fixedTerm m J a ≃ₗ[R n m] (plain m J).cube.Term a where
  toFun x := (atOne m J).degree a x.val
  invFun x := ⟨(liftOne m J).degree a x,fun τ => invariant_lift a τ x⟩
  map_add' x y := map_add _ x.val y.val
  map_smul' r x := map_smul _ r x.val
  left_inv x := by
    apply Subtype.ext
    change (liftOne m J).degree a ((atOne m J).degree a x.val) = x.val
    rw [trace_proj]
    have hh : ∀ τ, (inputS J τ).degree a x.val = x.val := x.property
    simp only [hh,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul (R n m),smul_smul,weigh_mul,one_smul]
  right_inv x := right_inverse a x

def fixedD (m : ℕ) (J : Finset (Fin n)) (a : ℕ) :
    fixedTerm m J a →ₗ[R n m] fixedTerm m J (a+1) :=
  (((twist m J).cube.d a).comp (fixedTerm m J a).subtype).codRestrict _ (fun x τ => by
    change (inputS J τ).degree (a+1) ((twist m J).cube.d a x.val) =
      (twist m J).cube.d a x.val
    rw [← Cube.Hom.comm,x.property τ])

theorem lemma36_dual (m : ℕ) (J : Finset (Fin n)) (a : ℕ) (x : fixedTerm m J a) :
    fixedEquiv m J (a+1) (fixedD m J a x) =
      (plain m J).cube.d a (fixedEquiv m J a x) :=
  ((atOne m J).comm a x.val).symm

end IsoComm.V19.Hilb
