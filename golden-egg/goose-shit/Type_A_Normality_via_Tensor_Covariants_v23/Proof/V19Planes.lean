import Proof.V19CxActions
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Ordered planes and the rational input action

The spectator variables z are fixed throughout. The variables p carry the
permutation action. On an ordering σ the j-th input evaluates at p(σ j).
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring MvPolynomial Equiv

abbrev R (n m : ℕ) := TestPoly n m
abbrev K (n m : ℕ) := FractionRing (R n m)

variable {n m : ℕ}

abbrev embed (n m : ℕ) := algebraMap (R n m) (K n m)

lemma embed_inj (n m : ℕ) : Function.Injective (embed n m) :=
  IsFractionRing.injective _ _

@[simp] lemma embed_zero {a : R n m} : embed n m a = 0 ↔ a = 0 :=
  map_eq_zero_iff _ (embed_inj n m)

def px (n : ℕ) (k : Fin m) : R n m := X (.inr (.inl k))
def py (n : ℕ) (k : Fin m) : R n m := X (.inr (.inr k))
def zx (m : ℕ) (i : Fin n) : R n m := X (.inl (.inl i))
def zy (m : ℕ) (i : Fin n) : R n m := X (.inl (.inr i))

lemma px_inj (n m : ℕ) : Function.Injective (@px m n) := by
  intro i j h
  simpa [px] using (X_injective (R := ℂ) h : (Sum.inr (.inl i) : CoordIndex n m) =
    .inr (.inl j))

@[simp] lemma q_px (σ : Orderings m) (k : Fin m) :
    qPoly σ (px n k) = px n (σ k) := ev_X _ _

@[simp] lemma q_py (σ : Orderings m) (k : Fin m) :
    qPoly σ (py n k) = py n (σ k) := ev_X _ _

@[simp] lemma q_zx (σ : Orderings m) (i : Fin n) :
    qPoly σ (zx m i) = zx m i := ev_X _ _

@[simp] lemma q_zy (σ : Orderings m) (i : Fin n) :
    qPoly σ (zy m i) = zy m i := ev_X _ _

@[simp] lemma q_id (a : R n m) : qPoly 1 a = a := by
  suffices qPoly (n := n) (m := m) 1 = AlgHom.id ℂ _ from DFunLike.congr_fun this a
  apply algHom_ext
  rintro (i|k|k) <;> exact ev_X _ _

def permR (n : ℕ) (σ : Orderings m) : R n m ≃+* R n m where
  toFun := qPoly σ
  invFun := qPoly σ⁻¹
  left_inv x := by rw [← qPoly_mul,inv_mul_cancel,q_id]
  right_inv x := by rw [← qPoly_mul,mul_inv_cancel,q_id]
  map_mul' := map_mul _
  map_add' := map_add _

def perm (n : ℕ) (σ : Orderings m) : K n m ≃+* K n m :=
  IsFractionRing.ringEquivOfRingEquiv (permR n σ)

@[simp] lemma perm_embed (σ : Orderings m) (p : R n m) :
    perm n σ (embed n m p) = embed n m (qPoly σ p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

@[simp] lemma perm_one (x : K n m) : perm n 1 x = x := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (R n m) x
  rw [map_div₀,perm_embed,perm_embed,q_id,q_id]

lemma perm_mul (σ τ : Orderings m) (x : K n m) :
    perm n (σ * τ) x = perm n σ (perm n τ x) := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (R n m) x
  simp only [map_div₀,perm_embed,qPoly_mul]

def fixed (x : K n m) : Prop := ∀ σ : Orderings m, perm n σ x = x

def orbitSum (x : K n m) : K n m := ∑ σ : Orderings m, perm n σ x

lemma fixed_sum (x : K n m) : fixed (orbitSum x) := by
  intro σ
  rw [orbitSum,map_sum]
  simp only [← perm_mul]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => perm n τ x)

lemma fixed_orbit_prod (x : K n m) : fixed (∏ σ : Orderings m, perm n σ x) := by
  intro σ
  rw [map_prod]
  simp only [← perm_mul]
  exact Equiv.prod_comp (Equiv.mulLeft σ) (fun τ => perm n τ x)

end IsoComm.V19.Hilb
