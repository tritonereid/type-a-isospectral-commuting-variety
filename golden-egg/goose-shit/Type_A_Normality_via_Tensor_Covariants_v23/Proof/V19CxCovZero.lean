import Proof.V19CxPolyZero

/-!
# Degree zero of the covariant complex, component by component
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Coloring

lemma entry_at {c : Labels n m} (hc : Function.Injective c) (F : Raw n m) (σ : Orderings m) :
    entry c (c ∘ σ) F = ev c (F σ) := by
  rw [entry,Finset.sum_eq_single σ]
  · exact ite_eq_left rfl
  · intro τ _ hτ
    apply ite_eq_right
    intro he
    exact hτ (Equiv.ext fun k => hc (congrFun he.symm k))
  · simp

lemma label_injective (k : Fin m) (i : Fin n) : Function.Injective (label k i) := by
  intro u v he
  by_cases hu : u = k <;> by_cases hv : v = k <;> simp [label,hu,hv] at he <;> grind

lemma rel_single {k : Fin m} {F : Raw n m} :
    F ∈ rel n {k} ↔ ∀ σ i, ev (label k i) (F σ) = 0 := by
  constructor
  · intro h σ i
    rw [← entry_at (label_injective k i)]
    exact mem_rel.mp h _ (valid_label k i) _
  intro h
  apply mem_rel.mpr
  intro c hc t
  obtain ⟨i,rfl⟩ := only_label hc
  simp [entry,h]

def covStart (n m : ℕ) : Raw n m →ₗ[R n m] term n m 0 :=
  LinearMap.pi fun E => pack n E.val

lemma covStart_surj (n m : ℕ) : Function.Surjective (covStart n m) := by
  intro x
  obtain ⟨p,hp⟩ := pack_surjective n ∅ (x (emptyIndex m))
  refine ⟨p,?_⟩
  funext E
  rw [only_empty E]
  exact hp

lemma covStart_inj (n m : ℕ) : Function.Injective (covStart n m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have h : pack n (∅ : Finset (Fin m)) p = 0 := congrFun hp (emptyIndex m)
  have h0 : Cx.Valid (∅ : Finset (Fin m)) (Sum.inr : Fin m → Label n m) :=
    ⟨by simp,fun _ _ => rfl⟩
  funext σ
  have hu := mem_rel.mp (pack_eq_zero.mp h) _ h0 (Sum.inr ∘ σ)
  rw [entry_at Sum.inr_injective] at hu
  exact (q_id (p σ)).symm.trans hu

lemma covStart_closed (F : Raw n m) :
    (covCube n m).d 0 (covStart n m F) = 0 ↔ ∀ σ, F σ ∈ unionIdeal n m := by
  have h (k : Fin m) :
      (covCube n m).d 0 (covStart n m F) (oneIndex k) = pack n {k} F := by
    rw [d_single]; rfl
  constructor
  · intro he σ
    apply mem_union.mpr
    intro k i
    exact rel_single.mp (pack_eq_zero.mp ((h k).symm.trans (congrFun he _))) σ i
  · intro he
    funext E
    obtain ⟨k,rfl⟩ := only_single E
    exact (h k).trans (pack_eq_zero.mpr (rel_single.mpr fun σ i => mem_union.mp (he σ) k i))

def component (n m : ℕ) : (Orderings m → unionIdeal n m) →ₗ[R n m] Raw n m :=
  LinearMap.pi fun σ => (unionIdeal n m).subtype.comp (LinearMap.proj σ)

def covH0 (n m : ℕ) :
    (Orderings m → unionIdeal n m) ≃ₗ[R n m] LinearMap.ker ((covCube n m).d 0) :=
  LinearEquiv.ofBijective (((covStart n m).comp (component n m)).codRestrict _
    fun p => (covStart_closed _).mpr (fun σ => (p σ).property)) <| by
    constructor
    · intro p q h
      have he : component n m p = component n m q := covStart_inj n m (congrArg Subtype.val h)
      exact funext fun σ => Subtype.ext (congrFun he σ)
    · rintro ⟨x,hx⟩
      obtain ⟨p,rfl⟩ := covStart_surj n m x
      exact ⟨fun σ => ⟨p σ,(covStart_closed p).mp hx σ⟩,rfl⟩

end IsoComm.V19.Hilb.Incidence
