import Proof.V19CxFlabbyCube
import Mathlib.Algebra.Module.LocalizedModule.Away

/-! Acyclicity by clearing denominators at a finite collection of vertices. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open Cx

variable {R : Type} [CommRing R] {t d : ℕ} {C : Cube R t} {j : Fin t}

open scoped Classical

def LocalVertex (C : Cube R t) (j : Fin t) (r : R) : Prop :=
  ∀ D : Finset (Fin t), IsLocalizedModule.Away r (C.map (Finset.subset_insert j D))

lemma LocalVertex.annihilate {r : R} (h : LocalVertex C j r) {x : C.Term d}
    (hd : C.d d x = 0) (hx : away (C:=C) x j) :
    ∃ n : ℕ, r ^ n • x = 0 := by
  have e (D : Cell t d) : ∃ n : ℕ, r ^ n • x D = 0 := by
    have := h D.val
    obtain ⟨n,hn⟩ := IsLocalizedModule.Away.exists_of_eq r
      ((away_zero hx hd D).trans (map_zero _).symm)
    exact ⟨n,hn.trans (smul_zero _)⟩
  choose n hn using e
  refine ⟨Finset.univ.sup n,funext fun D => ?_⟩
  rw [Pi.smul_apply,Pi.zero_apply,← Nat.sub_add_cancel (Finset.le_sup (f:=n)
    (Finset.mem_univ D)),pow_add,mul_smul,hn,smul_zero]

lemma LocalVertex.lift {r : R} (h : LocalVertex C j r) (x : C.Term (d+1)) :
    ∃ (n : ℕ) (y : C.Term d), away (C:=C) (r ^ n • x - C.d d y) j := by
  have e (D : Cell t d) : ∃ (n : ℕ) (y : C.obj D.val), (j ∈ D.val → y = 0) ∧
      ∀ hn : j ∉ D.val, C.map (Finset.subset_insert j _) y =
        r ^ n • (sign R (insert j D.val) j • x (up D hn)) := by
    by_cases hj : j ∈ D.val
    · exact ⟨0,0,fun _ => rfl,fun h => (h hj).elim⟩
    have := h D.val
    obtain ⟨n,y,hy⟩ := IsLocalizedModule.Away.surj (C.map (Finset.subset_insert j D.val))
      r (sign R (insert j D.val) j • x (up D hj))
    exact ⟨n,y,fun h => (hj h).elim,fun _ => hy.symm⟩
  choose n y hy he using e
  let N := Finset.univ.sup n
  refine ⟨N,fun D => r ^ (N - n D) • y D,eliminate ?_ ?_⟩
  · intro D hD
    exact (congrArg (r ^ (N - n D) • ·) (hy D hD)).trans (smul_zero _)
  · intro D hD
    rw [map_smul,he D hD,← mul_smul,← pow_add,
      Nat.sub_add_cancel (show n D ≤ N from Finset.le_sup (Finset.mem_univ D)),Pi.smul_apply,
      smul_comm]

theorem exact_local {r : Fin t → R} (hr : Ideal.span (Set.range r) = ⊤)
    (h : ∀ j, LocalVertex C j (r j)) : Exact C := by
  intro d x hd
  let a : Ideal R := (LinearMap.range (C.d d)).comap (LinearMap.toSpanSingleton R _ x)
  have hain : Ideal.span (Set.range r) ≤ a.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨n,y,hy⟩ := (h j).lift x
    obtain ⟨k,hk⟩ := (h j).annihilate (by rw [map_sub,map_smul,hd,C.d_d,smul_zero,sub_self]) hy
    rw [smul_sub,sub_eq_zero,← map_smul,← mul_smul,← pow_add] at hk
    exact ⟨k+n,r j ^ k • y,hk.symm⟩
  rw [hr] at hain
  obtain ⟨n,hn⟩ := hain (show (1 : R) ∈ (⊤ : Ideal R) from trivial)
  rw [one_pow] at hn
  change (1 : R) • x ∈ LinearMap.range (C.d d) at hn
  rw [one_smul] at hn
  exact hn

end IsoComm.V19.Cech.Direct

