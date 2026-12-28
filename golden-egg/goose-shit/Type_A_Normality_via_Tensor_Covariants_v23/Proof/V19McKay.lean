import Proof.V19OperatorEquiv
import Proof.V19Cech
import Proof.V19CxSym

/-!
# The two affine Čech transforms and their input actions

The first complex takes regular sections of the ideal product on the
ordered charts. The second also contains the dual of the ordered algebra,
realized by linear operators on that algebra with values in the product.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring Equiv Cech
open scoped Classical

variable {n m : ℕ} {S : Finset (Fin (count n m))} {J : Finset (Fin n)}

def plain (m : ℕ) (J : Finset (Fin n)) : Cover (R n m) (K n m) (count n m) :=
  ⟨fun S => sections S J, fun _ _ h => sections_mono h⟩

def twist (m : ℕ) (J : Finset (Fin n)) : Cover (R n m) (Op n m) (count n m) :=
  ⟨fun S => operators S J, fun _ _ h => operators_mono h⟩

def opS (n : ℕ) (τ : Orderings m) : Module.End (R n m) (Op n m) where
  toFun F σ := F (σ * τ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma opS_apply (τ : Orderings m) (F : Op n m) (σ : Orderings m) :
    opS n τ F σ = F (σ * τ) := rfl

lemma opS_one (F : Op n m) : opS n 1 F = F := by
  funext σ; simp

lemma opS_mul (σ τ : Orderings m) (F : Op n m) :
    opS n (σ*τ) F = opS n σ (opS n τ F) := by
  funext π
  simp only [opS_apply,mul_assoc]

/-- Contragredient permutation action in Definition 3.5. -/
lemma apply_opS (τ : Orderings m) (F : Op n m) (x : K n m) :
    applyOp (opS n τ F) x = applyOp F (perm n τ⁻¹ x) := by
  rw [applyOp,applyOp]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  exact Finset.sum_congr rfl fun σ _ => by
    simp only [opS_apply,Equiv.coe_mulRight,← perm_mul,mul_inv_cancel_right]

lemma opS_mem (τ : Orderings m) {F : Op n m} (h : F ∈ operators S J) :
    opS n τ F ∈ operators S J := by
  apply mem_ops.mpr
  intro p
  rw [apply_opS,perm_embed]
  exact mem_ops.mp h _

lemma pre_mem (p : R n m) {F : Op n m} (h : F ∈ operators S J) :
    pre (embed n m p) F ∈ operators S J := by
  apply mem_ops.mpr
  intro q
  rw [apply_pre,← map_mul]
  exact mem_ops.mp h _

lemma opS_pre (τ : Orderings m) (p : R n m) (F : Op n m) :
    opS n τ (pre (embed n m p) F) = pre (embed n m (qPoly τ p)) (opS n τ F) := by
  funext σ
  simp only [opS_apply,pre_apply,qPoly_mul,perm_embed]

def inputS (J : Finset (Fin n)) (τ : Orderings m) :
    (twist m J).cube.Hom (twist m J).cube :=
  Cover.morph (opS n τ) fun _ _ h => opS_mem τ h

def inputQ (J : Finset (Fin n)) (p : R n m) :
    (twist m J).cube.Hom (twist m J).cube :=
  Cover.morph (pre (embed n m p)) fun _ _ h => pre_mem p h

def evaluation (J : Finset (Fin n)) (p : R n m) :
    (twist m J).cube.Hom (plain m J).cube :=
  Cover.morph (moment (embed n m p)) fun _ _ h => mem_ops.mp h p

def atOne (m : ℕ) (J : Finset (Fin n)) :
    (twist m J).cube.Hom (plain m J).cube :=
  Cover.morph (moment 1) fun _ _ h =>
    mem_ops_iff.mp h _ (one_mem _)

def transfer (n m : ℕ) : K n m →ₗ[R n m] Op n m where
  toFun x _ := weigh n m • x
  map_add' x y := funext fun _ => smul_add _ x y
  map_smul' a x := funext fun _ => smul_comm _ a x

@[simp] lemma transfer_apply (x : K n m) (σ : Orderings m) :
    transfer n m x σ = weigh n m • x := rfl

lemma transfer_mem {x : K n m} (h : x ∈ sections S J) :
    transfer n m x ∈ operators S J := by
  apply mem_ops.mpr
  intro p
  refine (sections S J).sum_mem fun σ _ => ?_
  rw [mul_comm]
  exact mul_section (perm_mem (poly_mem _ _) _) ((sections S J).smul_mem _ h)

def liftOne (m : ℕ) (J : Finset (Fin n)) :
    (plain m J).cube.Hom (twist m J).cube :=
  Cover.morph (transfer n m) fun _ _ h => transfer_mem h

end IsoComm.V19.Hilb
