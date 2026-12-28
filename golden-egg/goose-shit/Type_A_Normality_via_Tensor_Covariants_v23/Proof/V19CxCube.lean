import Proof.V19CxBase

/-!
# Face maps in Definitions 2.1 through 2.5

Passing to a larger degree-one set substitutes the appropriate
coordinates of the chosen eigenvalue, and sums over the inputs that
can have contributed this value. This is tensor evaluation in the
diagonal basis. The resulting maps form an unsigned commutative cube.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

def merge (c : Labels n m) : Label n m → Label n m := Sum.elim Sum.inl c

@[simp] lemma merge_inl (c : Labels n m) (i : Fin n) : merge c (.inl i) = .inl i := rfl
@[simp] lemma merge_inr (c : Labels n m) (k : Fin m) : merge c (.inr k) = c k := rfl

lemma ev_ev (b c : Labels n m) (f : TestPoly n m) :
    ev c (ev b f) = ev (merge c ∘ b) f := by
  suffices (ev c).comp (ev b) = ev (merge c ∘ b) from DFunLike.congr_fun this f
  apply algHom_ext
  rintro (i|k|k)
  · simp [repl]
  · simp only [AlgHom.comp_apply, ev_X, repl, Function.comp_apply]
    cases b k <;> rfl
  · simp only [AlgHom.comp_apply, ev_X, repl, Function.comp_apply]
    cases b k <;> rfl

def truncate (D : Finset (Fin m)) (c : Labels n m) : Labels n m :=
  fun k => if k ∈ D then c k else .inr k

lemma Valid.truncate {c : Labels n m} (hc : Valid E c) (h : D ⊆ E) :
    Valid D (truncate D c) := by
  constructor
  · intro k hk
    simpa only [Cx.truncate, ite_eq_left hk] using hc.active k (h hk)
  · intro k hk
    simp [Cx.truncate, hk]

lemma Valid.merge_truncate {c : Labels n m} (hc : Valid E c) (h : D ⊆ E) :
    merge c ∘ Cx.truncate D c = c := by
  funext k
  by_cases hk : k ∈ D
  · obtain ⟨i,hi⟩ := hc.active k (h hk)
    simp [Cx.truncate,hk,hi]
  · simp [Cx.truncate,hk]

/-- Formula for the unsigned differential on diagonal matrix entries. -/
theorem entry_restrict {c : Labels n m} (hc : Valid E c) (h : D ⊆ E)
    (t : Labels n m) (F : Raw n m) :
    entry c t F =
      ∑ u : Labels n m, if t = merge c ∘ u then ev c (entry (truncate D c) u F) else 0 := by
  let b := truncate D c
  have hmerge : merge c ∘ b = c := hc.merge_truncate h
  have step (u : Labels n m) :
      (if t = merge c ∘ u then ev c (entry b u F) else 0) =
        ∑ σ : Orderings m, if u = b ∘ σ then
          (if t = merge c ∘ u then ev c (F σ) else 0) else 0 := by
    by_cases e : t = merge c ∘ u
    · simp [e, entry, map_sum, apply_ite (ev c), ev_ev, hmerge]
    · simp [e]
  conv_rhs =>
    change ∑ u : Labels n m, if t = merge c ∘ u then ev c (entry b u F) else 0
    simp only [step]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Fintype.sum_ite_eq', ← Function.comp_assoc, hmerge]

theorem rel_mono (n : ℕ) (h : D ⊆ E) : rel n D ≤ rel n E := by
  intro F hF c hc t
  rw [entry_restrict hc h]
  simp only [mem_rel.mp hF _ (hc.truncate h), map_zero, ite_self, Finset.sum_const_zero]

def faceMap (n : ℕ) (h : D ⊆ E) : Face n D →ₗ[TestPoly n m] Face n E :=
  (rel n D).mapQ (rel n E) LinearMap.id (rel_mono n h)

@[simp] lemma faceMap_pack (h : D ⊆ E) (F : Raw n m) :
    faceMap n h (pack n D F) = pack n E F := rfl

lemma faceMap_surjective (n : ℕ) (h : D ⊆ E) : Function.Surjective (faceMap n h) := by
  intro x
  obtain ⟨F, rfl⟩ := pack_surjective _ _ x
  exact ⟨pack n D F, rfl⟩

@[simp] lemma faceMap_self (x : Face n D) : faceMap n (Finset.Subset.refl D) x = x := by
  obtain ⟨F, rfl⟩ := pack_surjective _ _ x
  rfl

@[simp] lemma faceMap_faceMap (h : D ⊆ E) (h' : E ⊆ J) (x : Face n D) :
    faceMap n h' (faceMap n h x) = faceMap n (Finset.Subset.trans h h') x := by
  obtain ⟨F, rfl⟩ := pack_surjective _ _ x
  rfl

end IsoComm.V19.Cx
