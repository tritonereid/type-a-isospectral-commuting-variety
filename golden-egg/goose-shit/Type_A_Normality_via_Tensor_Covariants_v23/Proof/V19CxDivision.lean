import Proof.V19CxExpansion

/-!
# Polynomial division with coefficients in an arbitrary second ideal
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Matrix
variable (a : ↥S) {i : Fin n} {L : Ideal (U S)}

def remTerm (i : Fin n) (p q : ℕ) : universal S i :=
  ⟨residual a i p q,residual_mem a i p q⟩

def reconstruct (i : Fin n) (L : Ideal (U S)) :
    Series L →+ (universal S i ⊗[U S] L) :=
  Finsupp.liftAddHom fun d =>
    (TensorProduct.mk (U S) _ _ (remTerm a i (d true) (d false))).toAddMonoidHom

def Expansion (x : U S) (t : universal S i ⊗[U S] L) : Prop :=
  ∃ f : Series L, (∀ z w, MvPolynomial.eval (coords S z w) (poly L f) = setZ S i z w x) ∧
    reconstruct a i L f = t

variable {a}

lemma Expansion.add {x y : U S} {u v : universal S i ⊗[U S] L}
    (h : Expansion a x u) (g : Expansion a y v) : Expansion a (x+y) (u+v) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := g
  exact ⟨f+g,fun z w => by rw [map_add,map_add,map_add,hf,hg],map_add _ _ _⟩

lemma Expansion.zero : Expansion (i:=i) (L:=L) a 0 0 := by
  exact ⟨0,fun z w => by rw [map_zero,map_zero,map_zero],map_zero _⟩

lemma Expansion.trivial {u : universal S i ⊗[U S] L} (h : Expansion a 0 u) : u = 0 := by
  obtain ⟨f,hf,rfl⟩ := h
  have he := expansion_unique f fun z w => by rw [hf,map_zero]
  rw [he,map_zero]

variable (a)

lemma expansion_atom (p q : ℕ) (y : L) (hy : indep i y.val) :
    Expansion a (y.val * zpow S i p q) (remTerm a i p q ⊗ₜ[U S] y) := by
  refine ⟨Finsupp.single (degrees p q) y,eval_atom p q y hy,?_⟩
  rw [reconstruct,Finsupp.liftAddHom_apply_single,degrees_true,degrees_false]
  rfl

lemma division {x : U S} (hx : Expanded i ⊤ x) (y : L) (hy : indep i y.val) :
    ∃ (v : Fin m → U S) (w : universal S i),
      (∀ k, (mat a *ᵥ v) k = evalZ S i k x) ∧ x = w.val + synth a i v ∧
      Expansion a (x * y.val) (w ⊗ₜ[U S] y) := by
  induction hx with
  | atom p q r _ hr =>
    refine ⟨fun l => r * coeff a p q l, r • remTerm a i p q,?_,?_,?_⟩
    · intro k
      rw [map_mul,eval_zpow,show evalZ S i k r = r from hr _ _,
        ← sum_coeff a p q k,Finset.mul_sum]
      unfold Matrix.mulVec dotProduct
      exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
    · change _ = r * residual a i p q + _
      rw [Interpolation.residual,synth_smul,mul_sub,sub_add_cancel]
    · rw [mul_right_comm,smul_tmul]
      exact expansion_atom a p q (r • y) (hr.mul hy)
  | add hx hz h₁ h₂ =>
    obtain ⟨v,w,hv,hw,he⟩ := h₁
    obtain ⟨v',w',hv',hw',he'⟩ := h₂
    refine ⟨v+v',w+w',fun k => ?_,?_,?_⟩
    · rw [mulVec_add,Pi.add_apply,map_add,hv,hv']
    · rw [hw,hw',Submodule.coe_add,synth_add,add_add_add_comm]
    · rw [add_mul,add_tmul]
      exact he.add he'

lemma expansion_indep (x : universal S i) (y : L) (hy : indep i y.val) :
    Expansion a (x.val * y.val) (x ⊗ₜ[U S] y) := by
  obtain ⟨v,w,hv,hw,he⟩ := division a (Expanded.all i x.val) y hy
  have hzero : v = 0 := by
    apply injective a
    rw [mulVec_zero]
    exact funext fun k => (hv k).trans ((mem_universal x.val i).mp x.property k)
  have heq : x = w := Subtype.ext (by simpa [hzero,synth] using hw)
  rwa [← heq] at he


lemma expanded_mem {z : U S} (h : Expanded i L z) : z ∈ L := by
  induction h with
  | atom _ _ _ h _ => exact Ideal.mul_mem_right _ _ h
  | add _ _ h g => exact add_mem h g

lemma expansion_tmul {z : U S} (hz : Expanded i L z) (h : z ∈ L)
    (x : universal S i) : Expansion a (x.val * z) (x ⊗ₜ[U S] (⟨z,h⟩ : L)) := by
  induction hz generalizing x with
  | atom p q y hy hi =>
    let u : L := ⟨y,hy⟩
    have he : (⟨_,h⟩ : L) = zpow S i p q • u := Subtype.ext (mul_comm _ _)
    rw [he,← smul_tmul,mul_comm y,← mul_assoc,mul_comm x.val]
    exact expansion_indep a (zpow S i p q • x) u hi
  | @add s t hs ht ih ih' =>
    have hs' := expanded_mem hs
    have ht' := expanded_mem ht
    rw [show (⟨_,h⟩ : L) = (⟨s,hs'⟩ : L) + ⟨t,ht'⟩ from rfl,tmul_add,mul_add]
    exact (ih hs' x).add (ih' ht' x)

include a in
theorem ordered_binary {J : Finset (Fin n)} (hi : i ∉ J) :
    Function.Injective (Submodule.mulMap (universal S i) (idealProduct S J)) := by
  let : AddCommGroup (universal S i ⊗[U S] idealProduct S J) :=
    TensorProduct.addCommGroup (R:=U S) (M:=↥(universal S i)) (N:=↥(idealProduct S J))
  refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
  have h : Expansion a (Submodule.mulMap (universal S i) (idealProduct S J) t) t := by
    clear ht
    induction t using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add]; exact hx.add hy
    | tmul x y =>
      exact expansion_tmul a (expanded_product a hi y.property) y.property x
  rw [ht] at h
  exact h.trivial

end IsoComm.V19.Hilb.External

