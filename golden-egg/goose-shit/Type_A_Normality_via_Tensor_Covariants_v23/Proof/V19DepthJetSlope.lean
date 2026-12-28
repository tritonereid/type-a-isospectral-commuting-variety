import Proof.V19DepthJetBase

/-! # First derivatives at clusters of size at least two -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve.Jet
open Polynomial
variable {k : Type*} [Field k] {m : ℕ} {a b : Fin m → k} {F G : k[X]} {i : Fin m}

def Repeated (a : Fin m → k) (i : Fin m) := ∃ j, j ≠ i ∧ a j = a i

lemma Repeated.sq (h : Repeated a i) : (X - C (a i))^2 ∣ charpoly a := by
  obtain ⟨j,hji,haj⟩ := h
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩
  rw [charpoly,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),pow_two]
  apply mul_dvd_mul (dvd_refl _)
  simpa only [haj] using Finset.dvd_prod_of_mem (fun l => X - C (a l)) hj

lemma same_deriv {x : k} (h : (X - C x)^2 ∣ F - G) :
    (derivative F).eval x = (derivative G).eval x := by
  have hd : X - C x ∣ derivative (F-G) := by
    simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
  have he := dvd_iff_isRoot.mp hd
  rwa [IsRoot,map_sub,eval_sub,sub_eq_zero] at he

lemma Repeated.deriv (h : Repeated a i) (hF : charpoly a ∣ F - G) :
    (derivative F).eval (a i) = (derivative G).eval (a i) :=
  same_deriv (h.sq.trans hF)

lemma Repeated.nonzero (h : Repeated a i) (hG : charpoly a ∣ G.comp F - X) :
    (derivative F).eval (a i) ≠ 0 := by
  have hd := h.deriv hG
  intro hz
  simp [derivative_comp,hz] at hd

lemma e_eval {E : k[X]} (hE : ∀ i, (X - C (b i))^(m+2) ∣ E - C (a i))
    (i : Fin m) : E.eval (b i) = a i := by
  have hd := dvd_iff_isRoot.mp ((dvd_pow_self _ (show m+2 ≠ 0 by omega)).trans (hE i))
  rwa [IsRoot,eval_sub,eval_C,sub_eq_zero] at hd

lemma e_deriv {E : k[X]} (hE : ∀ i, (X - C (b i))^(m+2) ∣ E - C (a i))
    (i : Fin m) : (derivative E).eval (b i) = 0 := by
  simpa using same_deriv ((pow_dvd_pow _ (show 2 ≤ m+2 by omega)).trans (hE i))

def linear (E H : k[X]) (t : k) : k[X] := E + C t * (H - E)

lemma linear_one (E H : k[X]) : linear E H 1 = H := by
  simp [linear]

def forward (a : Fin m → k) (E F : k[X]) (t : k) : k[X] :=
  F.comp (linear (E.comp F) X t) %ₘ charpoly a

def backward (b : Fin m → k) (E G : k[X]) (t : k) : k[X] :=
  linear E G t %ₘ charpoly b

variable {E : k[X]} (hE : ∀ i, (X - C (b i))^(m+2) ∣ E - C (a i))
  (hF : ∀ i, F.eval (a i) = b i) (hG : charpoly a ∣ G.comp F - X)

lemma forward_one (a : Fin m → k) (E : k[X]) (h : F.degree < m) :
    forward a E F 1 = F := by
  rw [forward,linear_one,comp_X,modByMonic_eq_self_iff (monic a),degree]
  exact h

include hE hF
lemma linear_eval (t : k) (i : Fin m) :
    (linear (E.comp F) X t).eval (a i) = a i := by
  simp [linear,eval_comp,hF,e_eval hE]

lemma forward_eval (t : k) (i : Fin m) : (forward a E F t).eval (a i) = b i := by
  rw [forward,mod_apply,eval_comp,linear_eval hE hF,hF]

lemma forward_deriv (t : k) (hi : Repeated a i) :
    (derivative (forward a E F t)).eval (a i) = t * (derivative F).eval (a i) := by
  rw [forward,hi.deriv (dvd_modByMonic_sub _ _),derivative_comp,eval_mul,
    eval_comp,linear_eval hE hF]
  simp [linear,derivative_comp,eval_comp,hF,e_deriv hE,mul_comm]

end IsoComm.V19.Hilb.Curve.Jet
