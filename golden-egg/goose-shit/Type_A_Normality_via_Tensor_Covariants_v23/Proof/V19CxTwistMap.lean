import Proof.V19CxPlainCorrect
import Proof.V19CxSimple

/-!
# Polynomial inputs and alternating coefficient tests after reduction
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Bock Incidence Coloring

def readCoeff (n : ℕ) (b : Box m) (σ : Orderings m) : Op n m →ₗ[R n m] K n m where
  toFun F := embed n m (delta n b) * F σ
  map_add' _ _ := mul_add _ _ _
  map_smul' r F := by rw [Pi.smul_apply,mul_smul_comm]; rfl

@[simp] lemma readCoeff_apply (b : Box m) (σ : Orderings m) (F : Op n m) :
    readCoeff n b σ F = embed n m (delta n b) * F σ := rfl

def offer (n m : ℕ) : Raw n m →ₗ[R n m] Op n m where
  toFun F σ := embed n m (F σ)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' r F := funext fun σ => by
    change embed n m (r * F σ) = r • embed n m (F σ)
    rw [map_mul,Algebra.smul_def]

@[simp] lemma offer_apply (F : Raw n m) (σ : Orderings m) :
    offer n m F σ = embed n m (F σ) := rfl

lemma offer_mem (F : Raw n m) (hS : S.Nonempty) : offer n m F ∈ operators S ∅ :=
  global_twist.mpr (fun σ => ⟨F σ,by simp,rfl⟩) S hS

variable (rep : Fin m → Fin m) (D : Finset (Fin m))

abbrev opPart (S : Finset (Fin (count n m))) : Submodule (R n m) (Op n m) :=
  Ideal.ofList (diffs n rep D) • operators S ∅

def Records (f : Fin (count n m) → Op n m) (F : Raw n m) : Prop :=
  ∀ a, f a - offer n m F ∈ opPart rep D {a}

lemma records_iff (f : Fin (count n m) → Op n m) :
    ComesFrom (twist m (∅ : Finset (Fin n))) (diffs n rep D) f ↔
      ∃ F, Records rep D f F := by
  constructor
  · rintro ⟨g,hg⟩
    choose p _ hp using (global_twist (J:=∅)).mp g.property
    have he : offer n m p = g.val := funext hp
    exact ⟨p,fun a => by rw [he]; exact hg a⟩
  · rintro ⟨p,hp⟩
    exact ⟨⟨_,fun _ h => offer_mem p h⟩,hp⟩

lemma opPart_offer {F : Raw n m} (hr : ∀ i ∈ D, rep i ∉ D) (hS : S.Nonempty)
    (h : ∀ σ, cut rep D n (F σ) = 0) : offer n m F ∈ opPart rep D S := by
  apply map_reduction (offer n m) (A:=⊤) (fun x _ => offer_mem x hS)
  apply (red_pi (diffs n rep D) (N:=fun _ : Orderings m => R n m) F).mpr
  intro σ
  rw [red,Ideal.smul_eq_mul,Ideal.mul_top]
  exact (mem_diffs rep D hr _).mpr (h σ)

section
variable {rep D} {f : Fin (count n m) → Op n m} {F G : Raw n m}

lemma Records.smul (h : Records rep D f F) (z : R n m) :
    Records rep D (z • f) (z • F) := by
  intro a
  rw [Pi.smul_apply,map_smul,← smul_sub]
  exact (opPart rep D _).smul_mem _ (h a)

lemma Records.extract (h : Records rep D f F) (b : Box m) (σ : Orderings m) :
    Presents rep D (fun a => readCoeff n b σ (f a)) (delta n b * F σ) := by
  intro a
  have ht := map_reduction (readCoeff n b σ) (B:=sections {a} ∅)
    (fun _ hu => extract_mem hu b σ) (h a)
  rwa [map_sub,readCoeff_apply,readCoeff_apply,offer_apply,← map_mul] at ht

lemma Records.unique (h : Records rep D f F) (h' : Records rep D f G)
    (hr : ∀ i ∈ D, rep i ∉ D) (σ : Orderings m) :
    cut rep D n (F σ) = cut rep D n (G σ) := by
  have he := (h.extract (powers m) σ).unique (h'.extract (powers m) σ) hr
  rw [map_mul,map_mul,cut_power] at he
  exact mul_left_cancel₀ (powers_ne n m) he

lemma Records.congr (h : Records rep D f F) (hr : ∀ i ∈ D, rep i ∉ D)
    (he : ∀ σ, cut rep D n (F σ) = cut rep D n (G σ)) : Records rep D f G := by
  intro a
  rw [← sub_add_sub_cancel (f a) (offer n m F),← map_sub]
  refine add_mem (h a) (opPart_offer rep D hr (Finset.singleton_nonempty _) ?_)
  intro σ
  rw [Pi.sub_apply,map_sub,he σ,sub_self]

end

end IsoComm.V19.Hilb.Curve
