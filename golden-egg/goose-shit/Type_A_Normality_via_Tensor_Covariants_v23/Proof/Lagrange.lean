import Proof.Straighten
import Proof.Vandermonde

/-!
# Lagrange interpolation with two unseparated slots

Project to each of the outside slots by a Lagrange polynomial in the
second coordinate. This leaves a two by two minor on the selected slots.
-/

noncomputable section
open Matrix MvPolynomial
namespace IsoComm.Chart

variable {n r : ℕ} {i j : Fin n}

lemma prod_exterior {A : Type*} [CommMonoid A] (hij : i ≠ j) (f : Fin n → A) :
    (∏ k, f k) = f i * (f j * ∏ k ∈ exterior i j, f k) := by
  have h : Finset.univ = insert i (insert j (exterior i j)) := by
    ext k
    simp [exterior]
    tauto
  rw [h, Finset.prod_insert (by simp [exterior,hij]), Finset.prod_insert (by simp [exterior])]

lemma perm_exterior (hij : i ≠ j) (e : Equiv.Perm (Fin n))
    (he : ∀ k ∈ exterior i j, e k = k) : e = 1 ∨ e = Equiv.swap i j := by
  have h (k : Fin n) (hk : k = i ∨ k = j) : e k = i ∨ e k = j := by
    by_contra! hh
    have eq := e.injective (he (e k) (by simp [exterior,hh.1,hh.2]))
    exact (hk.elim (fun hi => hh.1 (eq.trans hi)) (fun hj => hh.2 (eq.trans hj)))
  have hn := e.injective.ne hij
  rcases h i (.inl rfl) with hi|hi
  · left
    have hj : e j = j := (h j (.inr rfl)).resolve_left (by rw [← hi]; exact hn.symm)
    apply Equiv.ext; intro k
    by_cases a : k = i
    · subst k; exact hi
    by_cases b : k = j
    · subst k; exact hj
    exact he k (by simp [exterior,a,b])
  · right
    have hj : e j = i := (h j (.inr rfl)).resolve_right (fun h => hn (hi.trans h.symm))
    apply Equiv.ext; intro k
    by_cases a : k = i
    · subst k; simpa using hi
    by_cases b : k = j
    · subst k; simpa using hj
    rw [Equiv.swap_apply_of_ne_of_ne a b, he k (by simp [exterior,a,b])]

lemma det_exterior {A : Type*} [CommRing A] (hij : i ≠ j) (M : Matrix (Fin n) (Fin n) A)
    (h : ∀ k ∈ exterior i j, ∀ l, k ≠ l → M k l = 0) :
    M.det = (∏ k ∈ exterior i j, M k k) * (M i i * M j j - M j i * M i j) := by
  let f (e : Equiv.Perm (Fin n)) : A := ((e.sign : ℤ) : A) * ∏ k, M (e k) k
  have hn : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i j := by
    intro e
    have eq := DFunLike.congr_fun e i
    simp [hij] at eq
  have he : M.det = ∑ e ∈ ({1,Equiv.swap i j} : Finset (Equiv.Perm (Fin n))), f e := by
    rw [det_apply']
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro e _ he
    have h' : ¬∀ k ∈ exterior i j, e k = k := by
      intro hk
      exact he (by simpa only [Finset.mem_insert,Finset.mem_singleton] using perm_exterior hij e hk)
    push Not at h'
    obtain ⟨k,hk,hne⟩ := h'
    have hv : k ≠ e.symm k := by
      intro h
      exact hne ((congrArg e h).trans (e.apply_symm_apply _))
    unfold f
    rw [Finset.prod_eq_zero (Finset.mem_univ (e.symm k))
      (by rw [e.apply_symm_apply]; exact h k hk _ hv), mul_zero]
  rw [he, Finset.sum_pair hn]
  have hp : (∏ k ∈ exterior i j, M (Equiv.swap i j k) k) = ∏ k ∈ exterior i j, M k k := by
    apply Finset.prod_congr rfl
    intro k hk
    simp only [exterior,Finset.mem_filter] at hk
    rw [Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.2.2]
  simp only [f, prod_exterior hij, Equiv.Perm.sign_swap hij, map_one,
    Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hp]
  simp
  ring


def rowProduct (f : Fin n → Fin r) (a b : Fin n → ℕ) (S : Fin n → Finset (Fin n)) :
    Matrix (Fin n) (Fin n) (PolyR n r) :=
  Matrix.of fun k l =>
    X (gVar (f k) l) * X (xVar l) ^ a k * X (yVar l) ^ b k *
      ∏ s ∈ S k, (X (yVar l) - X (yVar s))

theorem rowProduct_generated (f : Fin n → Fin r) (a b : Fin n → ℕ) (S : Fin n → Finset (Fin n)) :
    Generated 1 (rowProduct f a b S).det := by
  let I (k : Fin n) := ↥(S k).powerset
  let v (k : Fin n) (s : I k) := b k + (S k \ s.val).card
  let c (k : Fin n) (s : I k) : PolyR n r :=
    (-1) ^ s.val.card * ∏ h ∈ s.val, X (yVar h)
  have hc (k : Fin n) (s : I k) : Generated 0 (c k s) :=
    (Generated.pow_zero _ Generated.one.neg).mul (Generated.prod_zero fun h _ => Generated.varY h)
  convert Generated.det_sum (fun k (_ : I k) => f k) (fun k _ => a k) v c hc using 2
  refine Matrix.ext fun k l => ?_
  simp only [rowProduct,Matrix.of_apply,Finset.prod_sub,Finset.prod_const,Finset.mul_sum,
    c, v, pow_add, gVar, xVar, yVar]
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

def outerDisc {A : Type*} [CommRing A] (i j : Fin n) (z : Fin n → A) :=
  ∏ k ∈ exterior i j, ∏ s ∈ Finset.univ.erase k, (z k - z s)

def outerPoly (r : ℕ) (i j : Fin n) : PolyR n r := outerDisc i j (fun k => X (yVar k))

def outerCoord (i j : Fin n) : Coord n := outerDisc i j eigB


theorem projected (hij : i ≠ j) (w : Fin n → Fin r) (u v : Fin r) (a b : ℕ) :
    Generated 1 (exteriorMon i j w * outerPoly r i j *
      (X (gVar u i) * (X (gVar v j) * X (xVar j) ^ a * X (yVar j) ^ b)
       - (X (gVar v i) * X (xVar i) ^ a * X (yVar i) ^ b) * X (gVar u j))) := by
  let f (k : Fin n) := if k = i then u else if k = j then v else w k
  let l (z : ℕ) (k : Fin n) := if k = j then z else 0
  let S (k : Fin n) : Finset (Fin n) := if k = i ∨ k = j then ∅ else Finset.univ.erase k
  let M := rowProduct f (l a) (l b) S
  have hm (k : Fin n) (hk : k ∈ exterior i j) (p : Fin n) :
      M k p = X (gVar (w k) p) *
        ∏ s ∈ Finset.univ.erase k, (X (yVar p) - X (yVar s)) := by
    simp only [exterior,Finset.mem_filter] at hk
    simp [M,rowProduct,f,l,S,hk.2.1,hk.2.2]
  have hzero (k : Fin n) (hk : k ∈ exterior i j) (p : Fin n) (hne : k ≠ p) : M k p = 0 := by
    rw [hm k hk p, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ p⟩)
      (sub_self _), mul_zero]
  have hprod : (∏ k ∈ exterior i j, M k k) = exteriorMon i j w * outerPoly r i j := by
    unfold exteriorMon outerPoly outerDisc
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k hk => hm k hk k
  have hg : Generated 1 M.det := rowProduct_generated f (l a) (l b) S
  rw [det_exterior hij M hzero, hprod] at hg
  simpa [M,rowProduct,f,l,S,hij,hij.symm] using hg

theorem layer_generated (hij : i ≠ j) (w : Fin n → Fin r) (u v : Fin r) (t : Option Bool) :
    Generated 1 (layer i j w u v t * outerPoly r i j) := by
  have hm : Generated 1 (exteriorMon i j w * outerPoly r i j * core i j u v none) := by
    simpa [core] using projected hij w u v 0 0
  rcases t with _|(_|_)
  · rw [layer,mul_right_comm]; exact hm
  · convert (projected hij w u v 0 1).sub (hm.y i) using 1
    simp only [layer,core,xVar,yVar,pow_zero,pow_one,mul_one]
    ring
  · convert (projected hij w u v 1 0).sub (hm.x i) using 1
    simp only [layer,core,xVar,yVar,pow_zero,pow_one,mul_one]
    ring

theorem PairSpan.generated {d : ℕ} {P : PolyR n r} (hij : i ≠ j) (h : PairSpan i j d P) :
    Generated d (P * outerPoly r i j ^ d) := by
  induction h with
  | base h => simpa using h
  | layer w u v t => simpa using layer_generated hij w u v t
  | zero => rw [zero_mul]; exact .zero _
  | mul _ _ h k => rw [pow_add, mul_mul_mul_comm]; exact h.mul k
  | add _ _ h k => rw [add_mul]; exact h.add k

/-- Local interpolation for any pair and any number of colours and layers. -/
theorem interpolate_pair {d : ℕ} {P : PolyR n r} (hij : i ≠ j)
    (hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => d))
    (hp : AtPair i j d P) : Generated d (P * outerPoly r i j ^ d) :=
  (straighten hij hw hp).generated hij

end IsoComm.Chart
