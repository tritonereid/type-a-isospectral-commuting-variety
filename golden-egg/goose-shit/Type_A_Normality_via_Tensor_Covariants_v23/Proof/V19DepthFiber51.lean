import Proof.V19DepthCoord51

/-! # The basis on the locus without incidence after arbitrary base change -/

noncomputable section
namespace IsoComm.V19.Hilb.Compare
open Cx CategoryTheory CategoryTheory.Limits DerivedCategory Hyper Incidence
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

open TensorProduct

variable (A : Type*) [CommRing A] [Algebra (R n m) A]

def Off (n m : ℕ) (A : Type*) [CommRing A] [Algebra (R n m) A] : Prop :=
  ∀ i : Fin n, ∀ k : Fin m, ∃ b : R n m, graph i k b = 0 ∧ IsUnit (algebraMap (R n m) A b)

lemma common (h : Off n m A) :
    ∃ b : unionIdeal n m, IsUnit (algebraMap (R n m) A b.val) := by
  choose b hb hu using h
  have ht : (∏ i, ∏ k, b i k) ∈ unionIdeal n m := by
    rw [union_support,mem_supportIdeal]
    intro i _ k
    rw [map_prod,Finset.prod_eq_zero (Finset.mem_univ i)]
    rw [map_prod,Finset.prod_eq_zero (Finset.mem_univ k) (hb i k)]
  refine ⟨⟨_,ht⟩,?_⟩
  simp only [map_prod,IsUnit.prod_univ_iff,hu,implies_true]

def marker (b : unionIdeal n m) (σ : Orderings m) : V n m :=
  fun τ => if σ = τ then b else 0

lemma marker_apply (b : unionIdeal n m) (σ τ : Orderings m) :
    component n m (marker b σ) τ = if σ = τ then b.val else 0 := by
  change (marker b σ τ).val = _
  by_cases h : σ = τ <;> simp [marker,h]

lemma bijective_of_global {M : Type} [AddCommGroup M] [Module (R n m) M]
    (e : V n m ≃ₗ[R n m] M) (r : M →ₗ[R n m] Orderings m → R n m)
    (hr : ∀ p, r (e p) = component n m p) (h : Off n m A) :
    Function.Bijective (LocalBasis.coords A r) := by
  obtain ⟨b,hu⟩ := common A h
  apply LocalBasis.bijective A r _ b.val (fun σ => e (marker b σ)) _ hu
  · intro x y hh
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [hr,hr] at hh
    exact congrArg e (funext fun σ => Subtype.ext (congrFun hh σ))
  · intro σ τ
    rw [hr,marker_apply]

def source (h : Off n m A) :
    A ⊗[R n m] H (C n m) 0 ≃ₗ[A] (Orderings m → A) :=
  LinearEquiv.ofBijective (LocalBasis.coords A (cRead n m))
    (bijective_of_global A (cglobal n m) _ cRead_global h)

def target (h : Off n m A) :
    A ⊗[R n m] H (T n m) 0 ≃ₗ[A] (Orderings m → A) :=
  LinearEquiv.ofBijective (LocalBasis.coords A (tRead n m))
    (bijective_of_global A (tglobal n m) _ tRead_global h)

lemma fieldOff (F : Type*) [Field F] [Algebra (R n m) F]
    (h : ∀ i : Fin n, ∀ k : Fin m,
      (algebraMap (R n m) F (zx m i),algebraMap (R n m) F (zy m i)) ≠
      (algebraMap (R n m) F (px n k),algebraMap (R n m) F (py n k))) :
    Off n m F := by
  intro i k
  by_cases hx : algebraMap (R n m) F (zx m i) = algebraMap (R n m) F (px n k)
  · have hy : algebraMap (R n m) F (zy m i) ≠ algebraMap (R n m) F (py n k) :=
      fun hy => h i k (Prod.ext hx hy)
    exact ⟨zy m i - py n k, by simp, by rw [map_sub]; exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hy)⟩
  exact ⟨zx m i - px n k, by simp, by rw [map_sub]; exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx)⟩

end IsoComm.V19.Hilb.Compare
