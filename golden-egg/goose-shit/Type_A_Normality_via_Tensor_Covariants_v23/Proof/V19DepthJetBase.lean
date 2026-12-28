import Proof.V19DepthJet
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! # Congruences in a fiber with repeated roots -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve.Jet
open Polynomial
variable {k : Type*} [Field k] {m : ℕ} {a b : Fin m → k} {F G : k[X]}

def charpoly (a : Fin m → k) : k[X] := ∏ i, (X - C (a i))

lemma monic (a : Fin m → k) : (charpoly a).Monic :=
  monic_prod_X_sub_C _ _

lemma degree (a : Fin m → k) : (charpoly a).degree = m := by
  rw [degree_eq_natDegree (monic a).ne_zero,charpoly,natDegree_prod_of_monic _ _
    (fun i _ => monic_X_sub_C (a i))]
  simp

lemma dvd_charpoly (a : Fin m → k) (i : Fin m) : X - C (a i) ∣ charpoly a :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

lemma apply_eq (h : charpoly a ∣ F - G) (i : Fin m) : F.eval (a i) = G.eval (a i) := by
  have he := dvd_iff_isRoot.mp ((dvd_charpoly a i).trans h)
  rwa [IsRoot,eval_sub,sub_eq_zero] at he

lemma mod_apply (a : Fin m → k) (F : k[X]) (i : Fin m) :
    (F %ₘ charpoly a).eval (a i) = F.eval (a i) :=
  apply_eq (dvd_modByMonic_sub F (charpoly a)) i

lemma charpoly_dvd (h : ∀ i, (X - C (a i))^m ∣ F) : charpoly a ∣ F := by
  classical
  rw [charpoly, Finset.prod_comp (fun x => X - C x) a]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    exact IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (pow_dvd_pow _ (by simpa using
      (Finset.card_filter_le Finset.univ (fun j => a j = a i)))).trans (h i)

lemma comp_charpoly (h : ∀ i, F.eval (a i) = b i) :
    charpoly a ∣ (charpoly b).comp F := by
  rw [charpoly,charpoly,prod_comp]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  rw [sub_comp,X_comp,C_comp,← h i]
  exact X_sub_C_dvd_sub_C_eval

lemma comp_dvd (h : F ∣ G) (H : k[X]) : F.comp H ∣ G.comp H := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u.comp H,mul_comp _ _ _⟩

lemma right_comp {H : k[X]} (h : charpoly b ∣ F - G) (hH : ∀ i, H.eval (a i) = b i) :
    charpoly a ∣ F.comp H - G.comp H := by
  rw [← sub_comp]
  exact (comp_charpoly hH).trans (comp_dvd h H)

lemma left_comp (h : charpoly a ∣ F - G) (H : k[X]) :
    charpoly a ∣ H.comp F - H.comp G := by
  apply h.trans
  exact sub_dvd_aeval_sub F G H

lemma interpolate_comp {E : k[X]} {x y c : k} {N : ℕ}
    (hE : (X - C y)^N ∣ E - C c) (hF : F.eval x = y) :
    (X - C x)^N ∣ E.comp F - C c := by
  have he := comp_dvd hE F
  rw [pow_comp,sub_comp,sub_comp,X_comp,C_comp,C_comp,← hF] at he
  exact (pow_dvd_pow_of_dvd X_sub_C_dvd_sub_C_eval N).trans he

lemma vanishing_composite {E : k[X]} (hE : ∀ i, (X - C (b i))^(m+2) ∣ E - C (a i))
    (hF : ∀ i, F.eval (a i) = b i) (hG : ∀ i, G.eval (a i) = b i) :
    charpoly a ∣ E.comp F - E.comp G := by
  refine charpoly_dvd fun i => (pow_dvd_pow _ (Nat.le_add_right _ 2)).trans ?_
  rw [← sub_sub_sub_cancel_right (E.comp F) (E.comp G) (C (a i))]
  exact dvd_sub (interpolate_comp (hE i) (hF i)) (interpolate_comp (hE i) (hG i))

end IsoComm.V19.Hilb.Curve.Jet
