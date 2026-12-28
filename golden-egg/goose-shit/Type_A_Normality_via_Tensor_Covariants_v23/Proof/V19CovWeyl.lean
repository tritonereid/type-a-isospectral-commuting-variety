import Proof.V19CovDouble

/-!
# Schur–Weyl for complex tensor powers

The commutant of the place permutations has one matrix unit per common
multiplicity profile of a pair of words. Those matrices are the coefficients
of the generic tensor power. We use polynomial density of GL in all matrices,
then apply the finite double centralizer argument.
-/
noncomputable section
namespace IsoComm.V19.Weyl
open Cov Matrix MvPolynomial Equiv
variable {n m : ℕ}

def place (n : ℕ) (σ : Perm (Fin m)) : Tensor n m ℂ :=
  Matrix.of fun r s => if s = r ∘ σ then 1 else 0

lemma place_apply (σ : Perm (Fin m)) (r s : Word n m) :
    place n σ r s = if s = r ∘ σ then 1 else 0 := rfl

lemma place_one (n m : ℕ) : place n (1 : Perm (Fin m)) = 1 := by
  ext r s
  simp [place,Matrix.one_apply,eq_comm]

lemma place_mul (n : ℕ) (σ τ : Perm (Fin m)) :
    place n σ * place n τ = place n (σ * τ) := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [place_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true]; rfl

lemma place_star (n : ℕ) (σ : Perm (Fin m)) : (place n σ)ᴴ = place n σ⁻¹ := by
  ext r s
  have he : r = s ∘ σ ↔ s = r ∘ ⇑σ⁻¹ :=
    ⟨by intro h; rw [h]; funext i; simp,by intro h; rw [h]; funext i; simp⟩
  simp only [conjTranspose_apply,place_apply,he,apply_ite star,star_one,star_zero]

lemma place_invariant (B : Tensor n m ℂ)
    (hB : ∀ σ : Perm (Fin m), place n σ * B = B * place n σ)
    (r s : Word n m) (σ : Perm (Fin m)) :
    B (r ∘ σ) (s ∘ σ) = B r s := by
  have he := congrFun (congrFun (hB σ) r) (s ∘ σ)
  have h (a : Word n m) : s ∘ σ = a ∘ σ ↔ s = a :=
    ⟨fun e => funext fun i => by simpa using congrFun e (σ.symm i),fun e => by rw [e]⟩
  simpa only [Matrix.mul_apply,place_apply,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    h,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true] using he

abbrev Multiplicity (n : ℕ) := (Fin n × Fin n) →₀ ℕ

def profile (r s : Word n m) : Multiplicity n :=
  ∑ i, Finsupp.single (r i,s i) 1

lemma profile_card (r s : Word n m) (a : Fin n × Fin n) :
    profile r s a = Fintype.card {i // (r i,s i) = a} := by
  simp [profile,Fintype.card_subtype,Finsupp.single_apply,eq_comm]

lemma profile_match {r s u v : Word n m} (h : profile r s = profile u v) :
    ∃ σ : Perm (Fin m), u = r ∘ σ ∧ v = s ∘ σ := by
  let e (a : Fin n × Fin n) :
      {i // (u i,v i) = a} ≃ {i // (r i,s i) = a} :=
    Fintype.equivOfCardEq (by rw [← profile_card,← profile_card,h])
  refine ⟨ofFiberEquiv e,funext fun i => ?_,funext fun i => ?_⟩
  · exact (congrArg Prod.fst (ofFiberEquiv_map e i)).symm
  · exact (congrArg Prod.snd (ofFiberEquiv_map e i)).symm

def profileMatrix (m : ℕ) (d : Multiplicity n) : Tensor n m ℂ :=
  Matrix.of fun r s => if d = profile r s then 1 else 0

lemma decompose (B : Tensor n m ℂ)
    (hB : ∀ σ : Perm (Fin m), place n σ * B = B * place n σ) :
    ∃ (S : Finset (Multiplicity n)) (f : Multiplicity n → ℂ),
      B = ∑ d ∈ S, f d • profileMatrix m d := by
  classical
  let e (p : Word n m × Word n m) := profile p.1 p.2
  let S := Finset.univ.image e
  let f (d : Multiplicity n) :=
    if h : ∃ p, e p = d then B h.choose.1 h.choose.2 else 0
  have hf (r s : Word n m) : f (profile r s) = B r s := by
    have h : ∃ p, e p = profile r s := ⟨(r,s),rfl⟩
    simp only [f,dite_eq_left h]
    obtain ⟨σ,hu,hv⟩ := profile_match (show profile r s =
      profile h.choose.1 h.choose.2 from h.choose_spec.symm)
    rw [hu,hv,place_invariant _ hB]
  refine ⟨S,f,?_⟩
  ext r s
  have he : profile r s ∈ S :=
    Finset.mem_image.mpr ⟨(r,s),Finset.mem_univ _,rfl⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,profileMatrix,Matrix.of_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',he,ite_true,hf]

lemma eval_profile (r s : Word n m) (x : Fin n × Fin n → ℂ) (a : ℂ) :
    eval x (monomial (profile r s) a) = a * power (Matrix.of (fun i j => x (i,j))) m r s := by
  have h : monomial (profile r s) a = C a * monomial (profile r s) 1 := by
    rw [C_mul_monomial,mul_one]
  rw [h,map_mul,eval_C,profile,monomial_sum_one,map_prod]
  simp [← X_pow_eq_monomial]

lemma commutes_profile (T : Tensor n m ℂ)
    (hT : ∀ g : GL (Fin n) ℂ, T * power g.val m = power g.val m * T)
    (d : Multiplicity n) : T * profileMatrix m d = profileMatrix m d * T := by
  ext r s
  let L := ∑ w, monomial (profile w s) (T r w)
  let R := ∑ w, monomial (profile r w) (T w s)
  have he : L = R := by
    apply MvPolynomial.funext
    intro x
    have ha := Regular.ext_GL (Regular.matrix_poly L) (Regular.matrix_poly R) (by
      intro g
      have eq : Matrix.of (fun i j => g.val i j) = g.val := rfl
      simp only [L,R,map_sum,eval_profile,eq]
      exact (congrFun (congrFun (hT g) r) s).trans
        (Finset.sum_congr rfl fun _ _ => mul_comm _ _)) (Matrix.of fun i j => x (i,j))
    exact ha
  have hh := congrArg (fun P : MvPolynomial (Fin n × Fin n) ℂ => P.coeff d) he
  simp only [L,R,coeff_sum,coeff_monomial] at hh
  simpa only [Matrix.mul_apply,profileMatrix,Matrix.of_apply,ite_mul,mul_ite,one_mul,
    mul_one,zero_mul,mul_zero] using hh

def span (n m : ℕ) : Submodule ℂ (Tensor n m ℂ) :=
  Submodule.span ℂ (Set.range (place (m := m) n))

lemma left_mem {x : Tensor n m ℂ} (hx : x ∈ span n m) (σ : Perm (Fin m)) :
    place n σ * x ∈ span n m := by
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨τ,rfl⟩ := hx
    rw [place_mul]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx

/-- Every endomorphism of a tensor power commuting with GL is a linear
combination of place permutations, with no bound on its order. -/
theorem schur_weyl (T : Tensor n m ℂ)
    (hT : ∀ g : GL (Fin n) ℂ, T * power g.val m = power g.val m * T) :
    T ∈ span n m := by
  apply Centralizer.double (span n m) _ (Set.range (place (m := m) n))
  · rintro _ ⟨σ,rfl⟩ x hx
    rw [place_star]
    exact ⟨left_mem hx _,left_mem hx _⟩
  · intro B hB
    obtain ⟨S,f,rfl⟩ := decompose B (fun σ => hB _ ⟨σ,rfl⟩)
    rw [Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by
      rw [Matrix.smul_mul,Matrix.mul_smul,commutes_profile T hT]
  · exact Submodule.subset_span ⟨_,place_one n m⟩

end IsoComm.V19.Weyl
