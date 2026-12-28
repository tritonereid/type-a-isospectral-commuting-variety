import Proof.StairOrder

/-!
# Layer data for three columns

A normal layer compares pairs assigned equal exponents. At most one
layer uses the exceptional path graph with edges 02 and 12. A pair
costs one factor if the earlier of its steps has smaller encoded height.
-/
namespace IsoComm.Chart.Stair.Three

variable {m d : ℕ}

def risk (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (l : Fin d) (i j : Fin 3) : Prop :=
  e (l,i) < e (l,j) ∧
    ht (Ht x c (e (l,i)).val) i < ht (Ht x c (e (l,i)).val) j

def bad (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (l : Fin d) (i j : Fin 3) : Prop :=
  risk x c e l i j ∨ risk x c e l j i

def edge (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d)) (l : Fin d) (i j : Fin 3) : Prop :=
  k l i = k l j ∧ (l ∉ V ∨ i = 2 ∨ j = 2)

def badAt (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d)) (l : Fin d) (i j : Fin 3) : Prop :=
  edge k V l i j ∧ bad x c e l i j

instance (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (l : Fin d) (i j : Fin 3) : Decidable (risk x c e l i j) := by
  unfold risk; infer_instance

instance (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (l : Fin d) (i j : Fin 3) : Decidable (bad x c e l i j) := by
  unfold bad; infer_instance

instance (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d))
    (l : Fin d) (i j : Fin 3) : Decidable (edge k V l i j) := by
  unfold edge; infer_instance

instance (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d))
    (l : Fin d) (i j : Fin 3) : Decidable (badAt x c e k V l i j) := by
  unfold badAt; infer_instance

structure Ratchet (x : Fin 3 → ℕ) (c : Fin m → Fin 3) (e : Fin d × Fin 3 ≃ Fin m)
    (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d)) : Prop where
  steps : ∀ l i, c (e (l,i)) = i
  zero : ∀ l, k l 0 = 0
  le : ∀ l, k l 2 ≤ k l 1
  sum_one : (∑ l, k l 1) + 1 = x 1
  sum_two : (∑ l, k l 2) = x 2
  single : V.card ≤ 1
  vanish : ∀ l ∈ V, ∀ i, k l i = 0
  connect : ∀ l ∈ V, bad x c e l 0 1 → bad x c e l 0 2 ∨ bad x c e l 1 2
  cap : ∀ i j, i < j →
    (Finset.univ.filter fun l => badAt x c e k V l i j).card ≤ cost x c i j

end IsoComm.Chart.Stair.Three
