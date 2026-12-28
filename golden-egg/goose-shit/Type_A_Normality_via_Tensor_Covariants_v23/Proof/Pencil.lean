import Proof.SimpleSpectrum
import Mathlib.Data.Multiset.Fintype

/-!
# Recovering ordered joint eigenvalues from the characteristic pencils

Over an infinite field, equality for every scalar specialization is equality
as a polynomial in a formal parameter. The roots over the polynomial ring
are then the linear polynomials formed by the two coordinates. Equality of
root multisets produces a permutation, including when eigenvalues coincide.
-/

noncomputable section
open Polynomial Matrix
namespace IsoComm

variable {n : ℕ}

/-- Joint spectrum with multiplicities. The characteristic polynomial records
the eigenvalues of every linear combination in the asserted ordering. -/
def JointSpectrum (A B : Density.Sq n) (a b : Fin n → ℂ) : Prop :=
  ∀ u v : ℂ, (u • A + v • B).charpoly = ∏ i : Fin n, (X - C (u * a i + v * b i))

namespace Density

private theorem perm_of_map_eq {R : Type*} (f g : Fin n → R)
    (he : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, g (σ i) = f i := by
  classical
  have hc (x : R) : Fintype.card {i // f i = x} = Fintype.card {i // g i = x} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hc' := congrArg (Multiset.count x) he
    rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.filter_val] at hc'
    simpa only [Finset.card_def, eq_comm (a := x)] using hc'
  let e (x : R) := Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private theorem roots_indexed {R : Type*} [CommRing R] [IsDomain R] (f : Fin n → R) :
    (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := by
  have h := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
  rw [Multiset.map_map] at h
  exact h

private def affine (a b : ℂ) : ℂ[X] := C a + X * C b

private lemma affine_eval (a b t : ℂ) : (affine a b).eval t = a + t * b := by
  rw [affine, eval_add, eval_mul, eval_C, eval_X, eval_C]

private lemma affine_inj {a b a' b' : ℂ} (h : affine a b = affine a' b') :
    a = a' ∧ b = b' := by
  have ha := congrArg (eval 0) h
  have hb := congrArg (eval 1) h
  simp only [affine_eval, zero_mul, add_zero, one_mul] at ha hb
  rw [ha] at hb
  exact ⟨ha, add_left_cancel hb⟩

private lemma formal_pencil {a b a' b' : Fin n → ℂ}
    (h : ∀ t : ℂ, (∏ i, (X - C (a i + t * b i))) = ∏ i, (X - C (a' i + t * b' i))) :
    (∏ i, (X - C (affine (a i) (b i)))) = ∏ i, (X - C (affine (a' i) (b' i))) := by
  have aux (d e : Fin n → ℂ) (t : ℂ) :
      Polynomial.map (aeval t).toRingHom
        (∏ i, (X - C (affine (d i) (e i)))) =
        ∏ i, (X - C (d i + t * e i)) := by
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    change X - C (aeval t (affine (d i) (e i))) = _
    rw [coe_aeval_eq_eval, affine_eval]
  ext i : 2
  apply Polynomial.funext
  intro t
  have he := (aux a b t).trans ((h t).trans (aux a' b' t).symm)
  have hc := congrArg (fun p : ℂ[X] => p.coeff i) he
  simp only [coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_aeval_eq_eval] at hc
  exact hc

end Density

theorem JointSpectrum.perm {A B : Density.Sq n} {a b a' b' : Fin n → ℂ}
    (h : JointSpectrum A B a b) (h' : JointSpectrum A B a' b') :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, a' (σ i) = a i ∧ b' (σ i) = b i := by
  have he : ∀ t : ℂ, (∏ i, (X - C (a i + t * b i))) =
      ∏ i, (X - C (a' i + t * b' i)) := by
    intro t
    simpa only [one_mul] using (h 1 t).symm.trans (h' 1 t)
  have hroot := congrArg Polynomial.roots (Density.formal_pencil he)
  rw [Density.roots_indexed (fun i => Density.affine (a i) (b i)),
    Density.roots_indexed (fun i => Density.affine (a' i) (b' i))] at hroot
  obtain ⟨σ,hσ⟩ := Density.perm_of_map_eq _ _ hroot
  exact ⟨σ, fun i => Density.affine_inj (hσ i)⟩

/-- Any change of ordering preserves the same multiset. -/
theorem JointSpectrum.reorder {A B : Density.Sq n} {a b : Fin n → ℂ}
    (h : JointSpectrum A B a b) (σ : Equiv.Perm (Fin n)) :
    JointSpectrum A B (a ∘ σ) (b ∘ σ) := by
  intro u v
  rw [h u v]
  exact (Equiv.prod_comp σ (fun i => X - C (u * a i + v * b i))).symm

end IsoComm
