import Proof.Slots
import Proof.Based

/-! # Projecting determinant layers to two disjoint sets of slots -/

noncomputable section
open Matrix MvPolynomial
namespace IsoComm.Chart
variable {n r m k d : ℕ}

theorem Generated.step_induction {P : PolyR n r} (h : Generated (d+1) P)
    (motive : PolyR n r → Prop) (zero : motive 0)
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (xvar : ∀ P i, motive P → motive (P * X (xVar i)))
    (yvar : ∀ P i, motive P → motive (P * X (yVar i)))
    (step : ∀ P, Generated d P → ∀ f a b, motive (P * detTerm f a b)) :
    motive P := by
  generalize hd : d+1 = e at h
  induction h with
  | zero => exact zero
  | const => contradiction
  | add _ _ h k => exact add _ _ (h hd) (k hd)
  | x i _ h => exact xvar _ i (h hd)
  | y i _ h => exact yvar _ i (h hd)
  | @det e P f a b hP ih =>
    obtain rfl := Nat.succ.inj hd
    exact step P hP f a b

namespace Block

variable (e : Fin m ⊕ Fin k ≃ Fin n)

def left : Fin m ↪ Fin n :=
  ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩

def right : Fin k ↪ Fin n :=
  ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩

lemma left_right : Separate.Complementary (left e) (right e) := by
  constructor
  · intro i j
    exact e.injective.ne (Sum.inl_ne_inr)
  · intro p
    obtain ⟨i|j,rfl⟩ := e.surjective p
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨j,rfl⟩

def join {α : Type*} (f : Fin m → α) (g : Fin k → α) : Fin n → α := Sum.elim f g ∘ e.symm

@[simp] lemma join_left {α : Type*} (f : Fin m → α) (g : Fin k → α) (i : Fin m) :
    join e f g (left e i) = f i := by
  change Sum.elim f g (e.symm (e (.inl i))) = _
  simp
@[simp] lemma join_right {α : Type*} (f : Fin m → α) (g : Fin k → α) (i : Fin k) :
    join e f g (right e i) = g i := by
  change Sum.elim f g (e.symm (e (.inr i))) = _
  simp

def axis (c : Bool) (i : Fin n) : VarsR n r := if c then xVar i else yVar i

def planeRow (c : Bool) (f : Fin n → Fin r) (a b : Fin n → ℕ) (S : Fin n → Finset (Fin n)) :
    Matrix (Fin n) (Fin n) (PolyR n r) :=
  Matrix.of fun i j =>
    X (gVar (f i) j) * X (xVar j) ^ a i * X (yVar j) ^ b i *
      ∏ s ∈ S i, (X (axis c j) - X (axis c s))

lemma planeRow_generated (c : Bool) (f : Fin n → Fin r) (a b : Fin n → ℕ)
    (S : Fin n → Finset (Fin n)) : Generated 1 (planeRow c f a b S).det := by
  cases c
  · exact rowProduct_generated f a b S
  let I (k : Fin n) := ↥(S k).powerset
  let v (k : Fin n) (s : I k) := a k + (S k \ s.val).card
  let p (k : Fin n) (s : I k) : PolyR n r :=
    (-1) ^ s.val.card * ∏ h ∈ s.val, X (xVar h)
  have hp (k : Fin n) (s : I k) : Generated 0 (p k s) :=
    (Generated.pow_zero _ Generated.one.neg).mul (Generated.prod_zero fun h _ => Generated.varX h)
  convert Generated.det_sum (fun k (_ : I k) => f k) v (fun k _ => b k) p hp using 2
  refine Matrix.ext fun k l => ?_
  simp only [planeRow,Matrix.of_apply,Finset.prod_sub,Finset.prod_const,Finset.mul_sum,
    p, v, pow_add, axis, ite_true, gVar, xVar, yVar]
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring


def embed (a : Fin m ↪ Fin n) : PolyR m r →ₐ[ℂ] PolyR n r := rename (slots a)

lemma embed_zero (a : Fin m ↪ Fin n) {P : PolyR m r} (h : Generated 0 P) :
    Generated 0 (embed a P) := by
  refine Generated.map_zero _ ?_ ?_ h
  · intro i; rw [embed, rename_X]; exact Generated.varX (a i)
  · intro i; rw [embed, rename_X]; exact Generated.varY (a i)

def blockTerm (u : Fin m ↪ Fin n) (f : Fin m → Fin r) (a b : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) (PolyR n r) :=
  Matrix.of fun i j =>
    X (gVar (f i) (u j)) * X (xVar (u j)) ^ a i * X (yVar (u j)) ^ b i

lemma blockTerm_det (u : Fin m ↪ Fin n) (f : Fin m → Fin r) (a b : Fin m → ℕ) :
    (blockTerm u f a b).det = embed u (detTerm f a b) := by
  rw [detTerm,AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [blockTerm,of_apply,AlgHom.mapMatrix_apply,Matrix.map_apply,map_mul,map_pow,
    embed,rename_X]
  rfl

def mask (e : Fin m ⊕ Fin k ≃ Fin n) : Finset (Fin n) := Finset.univ.image (left e)

def factor (r : ℕ) (c : Bool) (j : Fin k) : PolyR n r :=
  ∏ i ∈ mask e, (X (axis c (right e j)) - X (axis c i))

def delta (r : ℕ) (c : Bool) : PolyR n r := ∏ j, factor e r c j


theorem single_layer (c : Bool) (f : Fin m → Fin r) (a b : Fin m → ℕ)
    (g : Fin k → Fin r) (u v : Fin k → ℕ) :
    Generated 1 (embed (left e) (detTerm f a b) * embed (right e) (detTerm g u v) *
      delta e r c) := by
  let M := planeRow c (join e f g) (join e a u) (join e b v)
    (join e (fun _ => ∅) (fun _ => mask e))
  let A := blockTerm (left e) f a b
  let D := blockTerm (right e) g u v
  let B := M.submatrix (left e) (right e)
  let E := Matrix.of fun i j => factor e r c j * D i j
  have hzero (i : Fin k) (j : Fin m) : M (right e i) (left e j) = 0 := by
    have hj : left e j ∈ mask e := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    simp only [M,planeRow,Matrix.of_apply,join_right]
    rw [Finset.prod_eq_zero hj (sub_self _),mul_zero]
  have he : M.submatrix e e = Matrix.fromBlocks A B 0 E := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · rw [fromBlocks_apply₁₁]
      change M (left e i) (left e j) = A i j
      simp [M,A,planeRow,blockTerm]
    · rw [fromBlocks_apply₁₂]
      rfl
    · rw [fromBlocks_apply₂₁]
      exact hzero i j
    · rw [fromBlocks_apply₂₂]
      change M (right e i) (right e j) = E i j
      simp only [M,E,D,planeRow,blockTerm,Matrix.of_apply,join_right,factor]
      rw [mul_comm]
  have hh : Generated 1 M.det := planeRow_generated _ _ _ _ _
  rw [← Matrix.det_submatrix_equiv_self e M,he,det_fromBlocks_zero₂₁] at hh
  unfold A E at hh
  rw [det_mul_row,blockTerm_det] at hh
  unfold D at hh
  rw [blockTerm_det,mul_comm (∏ j, factor e r c j), ← mul_assoc] at hh
  exact hh


@[simp] lemma embed_x (a : Fin m ↪ Fin n) (i : Fin m) :
    embed a (X (xVar (r := r) i)) = X (xVar (a i)) := by rw [embed,rename_X,slot_x]

@[simp] lemma embed_y (a : Fin m ↪ Fin n) (i : Fin m) :
    embed a (X (yVar (r := r) i)) = X (yVar (a i)) := by rw [embed,rename_X,slot_y]

theorem combine (c : Bool) {P : PolyR m r} {Q : PolyR k r} (hp : Generated d P)
    (hq : Generated d Q) :
    Generated d (embed (left e) P * embed (right e) Q * delta e r c ^ d) := by
  induction d generalizing P Q with
  | zero =>
    rw [pow_zero, mul_one]
    exact (embed_zero _ hp).mul (embed_zero _ hq)
  | succ d ih =>
    refine hp.step_induction
      (fun P => Generated (d+1) (embed (left e) P * embed (right e) Q * delta e r c ^ (d+1)))
      ?_ ?_ ?_ ?_ ?_
    · rw [map_zero, zero_mul, zero_mul]; exact .zero _
    · intro P U h k; rw [map_add, add_mul, add_mul]; exact h.add k
    · intro P i h
      rw [map_mul,embed_x,mul_right_comm _ (X _),mul_right_comm _ (X _)]
      exact h.x (left e i)
    · intro P i h
      rw [map_mul,embed_y,mul_right_comm _ (X _),mul_right_comm _ (X _)]
      exact h.y (left e i)
    intro P hp f a b
    refine hq.step_induction
      (fun Q => Generated (d+1) (embed (left e) (P * detTerm f a b) * embed (right e) Q *
        delta e r c ^ (d+1))) ?_ ?_ ?_ ?_ ?_
    · rw [map_zero,mul_zero,zero_mul]; exact .zero _
    · intro Q V h k; rw [map_add,mul_add,add_mul]; exact h.add k
    · intro Q i h
      rw [map_mul (embed (right e)),embed_x,← mul_assoc,mul_right_comm _ (X _)]
      exact h.x (right e i)
    · intro Q i h
      rw [map_mul (embed (right e)),embed_y,← mul_assoc,mul_right_comm _ (X _)]
      exact h.y (right e i)
    intro Q hq g u v
    rw [map_mul,map_mul,pow_succ,mul_mul_mul_comm _ _ (embed (right e) Q),
      mul_mul_mul_comm _ _ (delta e r c ^ d)]
    exact (ih hp hq).mul (single_layer e c f a b g u v)


def multiple (d : ℕ) (D : PolyR n r) : Submodule ℂ (PolyR n r) where
  carrier := {P | Generated d (P*D)}
  zero_mem' := by change Generated d (0*D); rw [zero_mul]; exact .zero _
  add_mem' := by
    intro P Q hp hq
    change Generated d ((P+Q)*D)
    rw [add_mul]
    exact Generated.add hp hq
  smul_mem' := by
    intro c P hp
    change Generated d ((c • P)*D)
    rw [smul_mul_assoc]
    exact Generated.smul c hp

def multiplier (c : Bool) (d : ℕ) (A : PolyR m r) (B : PolyR k r) : PolyR n r :=
  embed (left e) A * embed (right e) B * delta e r c ^ d

lemma separated (c : Bool) (P : PolyR n r) (A : PolyR m r) (B : PolyR k r)
    (ha : ∀ p, Generated d (Separate.slice (slots (left e)) p P * A))
    (hb : ∀ p, Generated d (Separate.slice (slots (right e)) p P * B)) :
    Generated d (P * multiplier e c d A B) := by
  refine Separate.product_induction (complementary (left_right e))
    (multiple d A) (multiple d B) (multiple d (multiplier e c d A B)) ?_ P ha hb
  intro U hu V hv
  change Generated d (embed (left e) U * embed (right e) V * multiplier e c d A B)
  have h := combine e c (P := U*A) (Q := V*B) (d := d) hu hv
  rw [map_mul,map_mul,mul_mul_mul_comm (embed _ U),mul_assoc] at h
  exact h

end Block
end IsoComm.Chart
