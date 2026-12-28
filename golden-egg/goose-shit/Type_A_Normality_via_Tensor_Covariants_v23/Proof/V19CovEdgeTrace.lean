import Proof.V19Planes
import Proof.V19CxSym
import Proof.V19CxLemma44

/-!
# Joint injectivity of the polynomial traces in the last possible degree

The common kernel of all traces after polynomial input operations is
stable under both input actions. Its fixed vectors vanish by averaging,
so Lemma 4.4 annihilates this kernel even on a nonclosed stalk.
-/

noncomputable section
namespace IsoComm.V19.Edge
open Hilb Cx Coloring
open scoped Classical
variable {n m a : ℕ} (P : Ideal (R n m)) [P.IsPrime]

lemma qmul (H G : R n m) (x : stalkTerm P a) :
    stalkQ P a H (stalkQ P a G x) = stalkQ P a (H*G) x := by
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    simp only [stalkQ,Cube.Hom.loc,LocalizedModule.map_mk]
    apply congrArg (fun y => LocalizedModule.mk y s)
    exact funext fun E => (actQ_mul H G (x E)).symm

lemma qone (x : stalkTerm P a) : stalkQ P a 1 x = x := by
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    simp only [stalkQ,Cube.Hom.loc,LocalizedModule.map_mk]
    apply congrArg (fun y => LocalizedModule.mk y s)
    exact funext fun E => actQ_one (x E)

lemma smul (τ σ : Orderings m) (x : stalkTerm P a) :
    stalkS P a τ (stalkS P a σ x) = stalkS P a (τ*σ) x := by
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    simp only [stalkS,Cube.Hom.loc,LocalizedModule.map_mk]
    apply congrArg (fun y => LocalizedModule.mk y s)
    exact funext fun E => (actS_mul τ σ (x E)).symm

lemma sq (τ : Orderings m) (H : R n m) (x : stalkTerm P a) :
    stalkQ P a H (stalkS P a τ x) = stalkS P a τ (stalkQ P a (qPoly τ⁻¹ H) x) := by
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    simp only [stalkS,stalkQ,Cube.Hom.loc,LocalizedModule.map_mk]
    apply congrArg (fun y => LocalizedModule.mk y s)
    funext E
    have h := actS_actQ (D := E.val) τ (qPoly τ⁻¹ H) (x E)
    rw [← qPoly_mul,mul_inv_cancel,q_id] at h
    exact h.symm

def blind (a : ℕ) : Submodule (Loc P) (stalkTerm P a) where
  carrier := {x | ∀ H : R n m, (∑ τ, stalkS P a τ (stalkQ P a H x)) = 0}
  zero_mem' H := by simp
  add_mem' := by
    intro x y hx hy H
    simp only [map_add,Finset.sum_add_distrib,hx H,hy H,add_zero]
  smul_mem' := by
    intro c x hx H
    simp only [map_smul,← Finset.smul_sum,hx H,smul_zero]

lemma stable_blind : Stable P (stalkS P a) (stalkQ P a) (blind P a) := by
  constructor
  · intro σ x hx H
    simp only [sq,smul]
    exact (Equiv.sum_comp (Equiv.mulRight σ)
      (fun τ => stalkS P a τ (stalkQ P a (qPoly σ⁻¹ H) x))).trans (hx _)
  · intro G x hx H
    simp only [qmul]
    exact hx _

lemma blind_zero (ha : (PrimeStratum P).rank = a) : blind P a = ⊥ := by
  subst a
  by_contra h
  obtain ⟨x,hx,hn,hf⟩ := stalk_detects P _ _ (bot_lt_iff_ne_bot.mpr h) (stable_blind P)
    ⟨fun _ x h => by change x = 0 at h;rw [h,map_zero]; exact zero_mem _,
      fun _ x h => by change x = 0 at h;rw [h,map_zero]; exact zero_mem _⟩
  have h₀ := hx 1
  simp only [qone,hf,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul (Loc P)] at h₀
  have he := congrArg (fun y => algebraMap (R n m) (Loc P) (weigh n m) • y) h₀
  change algebraMap (R n m) (Loc P) (weigh n m) •
    ((Fintype.card (Orderings m) : Loc P) • x) = _ • 0 at he
  rw [smul_zero,smul_smul,← map_natCast (algebraMap (R n m) (Loc P)),← map_mul,
    weigh_mul,map_one,one_smul] at he
  exact hn he

end IsoComm.V19.Edge
