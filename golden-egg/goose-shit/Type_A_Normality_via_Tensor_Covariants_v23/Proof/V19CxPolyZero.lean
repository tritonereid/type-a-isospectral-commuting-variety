import Proof.V19CxExchange

/-!
# Degree zero of the polygraph restriction cube
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Coloring

def emptyIndex (m : ℕ) : Cell m 0 := ⟨∅,rfl⟩
def oneIndex (k : Fin m) : Cell m 1 := ⟨{k},Finset.card_singleton _⟩

lemma only_empty (E : Cell m 0) : E = emptyIndex m :=
  Subtype.ext (Finset.card_eq_zero.mp E.property)

lemma only_single (E : Cell m 1) : ∃ k, E = oneIndex k := by
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp E.property
  exact ⟨k,Subtype.ext hk⟩

lemma d_single {A : Type} [CommRing A] (X : Cube A m) (x : X.Term 0) (k : Fin m) :
    X.d 0 x (oneIndex k) = X.map (without_subset (oneIndex k) ⟨k,Finset.mem_singleton_self _⟩)
      (x (without (oneIndex k) ⟨k,Finset.mem_singleton_self _⟩)) := by
  let l : ↥(oneIndex k).val := ⟨k,Finset.mem_singleton_self _⟩
  rw [Cube.d_apply,Finset.sum_eq_single l]
  · have hs : sign A (oneIndex k).val l.val = 1 := by
      simp [sign,l,oneIndex,Finset.filter_singleton]
    rw [hs,one_smul]
  · intro j _ hj
    exact (hj (Subtype.ext (Finset.mem_singleton.mp j.property))).elim
  · simp

def polyStart (n m : ℕ) : R n m →ₗ[R n m] polyTerm n m 0 :=
  LinearMap.pi fun E => polyPack n E.val

lemma polyStart_surj (n m : ℕ) : Function.Surjective (polyStart n m) := by
  intro x
  obtain ⟨p,hp⟩ := polyPack_surjective n ∅ (x (emptyIndex m))
  refine ⟨p,?_⟩
  funext E
  rw [only_empty E]
  exact hp

lemma polyStart_inj (n m : ℕ) : Function.Injective (polyStart n m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have h : polyPack n (∅ : Finset (Fin m)) p = 0 := congrFun hp (emptyIndex m)
  have h0 : Cx.Valid (∅ : Finset (Fin m)) (Sum.inr : Fin m → Label n m) :=
    ⟨by simp,fun _ _ => rfl⟩
  exact (q_id p).symm.trans (mem_graphIdeal.mp (polyPack_eq_zero.mp h) _ h0)

lemma polyStart_closed (p : R n m) :
    (polyCube n m).d 0 (polyStart n m p) = 0 ↔ p ∈ unionIdeal n m := by
  have h (k : Fin m) :
      (polyCube n m).d 0 (polyStart n m p) (oneIndex k) = polyPack n {k} p := by
    rw [d_single]; rfl
  rw [unionIdeal,Submodule.mem_iInf]
  constructor
  · intro he k
    exact polyPack_eq_zero.mp ((h k).symm.trans (congrFun he _))
  · intro he
    funext E
    obtain ⟨k,rfl⟩ := only_single E
    exact (h k).trans (polyPack_eq_zero.mpr (he k))

def polyH0 (n m : ℕ) : unionIdeal n m ≃ₗ[R n m] LinearMap.ker ((polyCube n m).d 0) :=
  LinearEquiv.ofBijective (((polyStart n m).comp (unionIdeal n m).subtype).codRestrict _
    fun p => (polyStart_closed p.val).mpr p.property) <| by
    constructor
    · exact fun _ _ h => Subtype.ext (polyStart_inj n m (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      obtain ⟨p,rfl⟩ := polyStart_surj n m x
      exact ⟨⟨p,(polyStart_closed p).mp hx⟩,rfl⟩

end IsoComm.V19.Hilb.Incidence
