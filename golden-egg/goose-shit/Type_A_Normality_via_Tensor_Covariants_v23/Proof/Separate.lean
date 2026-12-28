import Proof.Local

/-!
# Separating two groups of polynomial variables

Slice a polynomial by fixing every variable outside a given embedding.
Eliminating a nonzero value lowers the dimension of the space of slices.
This gives a decomposition into pure products with both factors satisfying
the given linear conditions.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Separate

variable {σ τ υ : Type*}
abbrev Pol (σ : Type*) := MvPolynomial σ ℂ

structure Complementary (a : τ ↪ σ) (b : υ ↪ σ) : Prop where
  disjoint : ∀ t u, a t ≠ b u
  cover : ∀ s, (∃ t, a t = s) ∨ ∃ u, b u = s

variable {a : τ ↪ σ} {b : υ ↪ σ}

lemma Complementary.symm (h : Complementary a b) : Complementary b a :=
  ⟨fun u t => (h.disjoint t u).symm, fun s => (h.cover s).symm⟩

def slice (a : τ ↪ σ) (p : σ → ℂ) : Pol σ →ₐ[ℂ] Pol τ :=
  aeval (Function.extend a X (C ∘ p))

@[simp] theorem slice_X (p : σ → ℂ) (t : τ) :
    slice a p (X (a t)) = X t := by
  rw [slice, aeval_X, a.injective.extend_apply]

theorem slice_other_X (h : Complementary a b) (p : σ → ℂ) (u : υ) :
    slice a p (X (b u)) = C (p (b u)) := by
  rw [slice, aeval_X, Function.extend_apply' _ _ _ (not_exists.mpr fun t => h.disjoint t u)]
  rfl

theorem slice_ext_X (a : τ ↪ σ) (p : σ → ℂ) (s : σ) (hs : ¬∃ t, a t = s) :
    slice a p (X s) = C (p s) := by
  rw [slice, aeval_X, Function.extend_apply' _ _ _ hs]
  rfl

@[simp] theorem slice_C (a : τ ↪ σ) (p : σ → ℂ) (z : ℂ) :
    slice a p (C z) = C z := (slice a p).commutes z

@[simp] theorem slice_rename (a : τ ↪ σ) (p : σ → ℂ) (P : Pol τ) :
    slice a p (rename a P) = P := by
  have h : (slice a p).comp (rename a) = AlgHom.id ℂ (Pol τ) := by
    apply MvPolynomial.algHom_ext
    intro t
    simp
  exact DFunLike.congr_fun h P

theorem slice_other (h : Complementary a b) (p : σ → ℂ) (P : Pol υ) :
    slice a p (rename b P) = C (eval (p ∘ b) P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ x y => rw [map_add,map_add,x,y,map_add,map_add]
  | mul_X _ s x => rw [map_mul,map_mul,x,rename_X,slice_other_X h,map_mul,eval_X,map_mul]; rfl

theorem eval_slice (a : τ ↪ σ) (p : σ → ℂ) (P : Pol σ) :
    eval (p ∘ a) (slice a p P) = eval p P := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ x y => rw [map_add,map_add,x,y,map_add]
  | mul_X _ s x =>
    rw [map_mul,map_mul,x,map_mul,eval_X]
    by_cases hs : ∃ t, a t = s
    · obtain ⟨t,rfl⟩ := hs
      rw [slice_X,eval_X]; rfl
    rw [slice_ext_X _ _ _ hs, eval_C]

theorem eval_swap (h : Complementary a b) (p q : σ → ℂ) (P : Pol σ) :
    eval (p ∘ a) (slice a q P) = eval (q ∘ b) (slice b p P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ x y => rw [map_add,map_add,x,y,map_add,map_add]
  | mul_X _ s x =>
    rw [map_mul,map_mul,x,map_mul,map_mul]
    rcases h.cover s with ⟨t,rfl⟩|⟨u,rfl⟩
    · rw [slice_X,slice_other_X h.symm,eval_X,eval_C]; rfl
    · rw [slice_X,slice_other_X h,eval_X,eval_C]; rfl

theorem slices_finite (a : τ ↪ σ) (P : Pol σ) :
    ∃ S : Submodule ℂ (Pol τ), S.FG ∧ ∀ p, slice a p P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨_,Submodule.fg_span_singleton (R := ℂ) (C z : Pol τ), ?_⟩
    intro p
    rw [slice_C]
    exact Submodule.subset_span (Set.mem_singleton _)
  | add P Q hp hq =>
    obtain ⟨S,hS,hs⟩ := hp
    obtain ⟨T,hT,ht⟩ := hq
    refine ⟨_,hS.sup hT,fun p => ?_⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hs p) (ht p)
  | mul_X P s hp =>
    obtain ⟨S,hS,hs⟩ := hp
    by_cases h : ∃ t, a t = s
    · obtain ⟨t,rfl⟩ := h
      refine ⟨_,hS.map (LinearMap.mulRight ℂ (X t : Pol τ)),fun p => ?_⟩
      rw [map_mul,slice_X]
      exact ⟨_,hs p,rfl⟩
    refine ⟨S,hS,fun p => ?_⟩
    rw [map_mul,slice_ext_X _ _ _ h,mul_comm]
    simpa [Algebra.smul_def] using S.smul_mem (p s) (hs p)


lemma smul_C {S : Submodule ℂ (Pol σ)} {P : Pol σ} (c : ℂ) (hp : P ∈ S) :
    C c * P ∈ S := by simpa [Algebra.smul_def] using S.smul_mem c hp

theorem product_induction (h : Complementary a b)
    (A : Submodule ℂ (Pol τ)) (B : Submodule ℂ (Pol υ))
    (T : Submodule ℂ (Pol σ))
    (hprod : ∀ U ∈ A, ∀ V ∈ B, rename a U * rename b V ∈ T)
    (P : Pol σ) (ha : ∀ p, slice a p P ∈ A) (hb : ∀ p, slice b p P ∈ B) : P ∈ T := by
  obtain ⟨S,hS,hs⟩ := slices_finite a P
  generalize he : Module.finrank ℂ S = n
  induction n using Nat.strong_induction_on generalizing S P with
  | ind n ih =>
  have hfin := Module.Finite.iff_fg.mpr hS
  by_cases h0 : ∀ p, eval p P = 0
  · have : P = 0 := MvPolynomial.funext fun p => by rw [h0,map_zero]
    rw [this]; exact T.zero_mem
  obtain ⟨p,hp⟩ := not_forall.mp h0
  let L := slice a p P
  let R := slice b p P
  let c := (eval p P)⁻¹
  let Q := P - C c * (rename a L * rename b R)
  let U := S ⊓ LinearMap.ker (aeval (R := ℂ) (p ∘ a)).toLinearMap
  have hU : U < S := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro hh
    have hv : aeval (R := ℂ) (p ∘ a) L = 0 := (hh (hs p)).2
    rw [aeval_eq_eval, show L = _ from rfl,eval_slice] at hv
    exact hp hv
  have hu : Module.Finite ℂ U := Module.Finite.of_injective
    (Submodule.inclusion hU.le) (Submodule.inclusion_injective _)
  have hlt : Module.finrank ℂ U < n := he ▸ Submodule.finrank_lt_finrank_of_lt hU
  have hqa (q : σ → ℂ) :
      slice a q Q = slice a q P - C c * (L * C (eval (q ∘ b) R)) := by
    unfold Q
    rw [map_sub,map_mul,slice_C,map_mul,slice_rename,slice_other h]
  have hqb (q : σ → ℂ) :
      slice b q Q = slice b q P - C c * (C (eval (q ∘ a) L) * R) := by
    unfold Q
    rw [map_sub,map_mul,slice_C,map_mul,slice_rename,slice_other h.symm]
  have hmem (D : Submodule ℂ (Pol τ)) (hd : ∀ q, slice a q P ∈ D) (q : σ → ℂ) :
      slice a q Q ∈ D := by
    rw [hqa, mul_comm L]
    exact D.sub_mem (hd q) (smul_C _ (smul_C _ (hd p)))
  have hQ : Q ∈ T := by
    apply ih _ hlt Q (hmem A ha) _ U (Module.Finite.iff_fg.mp hu) _ rfl
    · intro q
      rw [hqb]
      exact B.sub_mem (hb q) (smul_C _ (smul_C _ (hb p)))
    · intro q
      refine ⟨hmem S hs q,?_⟩
      change aeval (R := ℂ) (p ∘ a) (slice a q Q) = 0
      rw [aeval_eq_eval, hqa,map_sub,map_mul,eval_C,map_mul,eval_C,
        eval_swap h, show L = _ from rfl, eval_slice, ← mul_assoc]
      unfold R c
      rw [inv_mul_cancel₀ hp,one_mul,sub_self]
  exact (sub_add_cancel P _).symm ▸ T.add_mem hQ (smul_C c (hprod L (ha p) R (hb p)))

end IsoComm.Separate
