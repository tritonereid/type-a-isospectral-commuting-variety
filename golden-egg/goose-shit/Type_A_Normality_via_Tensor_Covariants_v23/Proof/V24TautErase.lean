import Proof.V24TautBicomplex

/-!
# Removing an upper triangle with only the earlier columns exact

To treat bidegree (i,j) it suffices to know exactness strictly to the
left of i. The primitive of a total boundary supported in rows at most
j may then be chosen in rows below j when j is positive.
-/

noncomputable section
namespace IsoComm.V23.Taut.Descent
open IsoComm.V23.Taut.Bicomplex IsoComm.V23.Taut.Bicomplex.Edge CategoryTheory HomologicalComplex
variable {A : Type} [CommRing A] {T : Table A} {i j k n : ℕ}

def Earlier (T : Table A) (i : ℕ) : Prop :=
  ∀ a, a < i → ∀ b, Function.Exact (T.v a b) (T.v a (b+1))

lemma step (pre : Earlier T i) (hn : n < i+j) (hk : j ≤ k+1)
    {x : T.Raw} (hx : x ∈ T.slice n) (hδ : Below (T:=T) (T.δ x) j)
    (h : Below (T:=T) x (k+1)) (hkn : k+1 ≤ n) :
    ∃ z : T.slice (n-1), Below (T:=T) (x - T.δ z.val) k := by
  let a := n - (k+1)
  have hv : T.v a (k+1) (x a (k+1)) = 0 := by
    have eh : T.H x a (k+1+1) = 0 := by
      generalize a = b
      cases b with
      | zero => rfl
      | succ b => rw [T.H_succ,h b _ (by omega),map_zero]
    have hd := hδ a (k+1+1) (by omega)
    rwa [T.δ_apply,eh,zero_add,T.V_succ] at hd
  obtain ⟨y,hy⟩ := (pre a (by omega) k _).mp hv
  have ha : a+k = n-1 := by omega
  refine ⟨⟨T.atom a k y,by rw [← ha]; exact T.atom_mem y⟩,?_⟩
  intro l b hb
  change x l b - T.δ (T.atom a k y) l b = 0
  by_cases hb' : k+1 < b
  · rw [T.atom_δ_above _ _ _ hb',h _ _ hb',sub_self]
  have : b = k+1 := by omega
  subst b
  by_cases e : l = a
  · subst l
    rw [T.atom_δ_top,hy,sub_self]
  rw [hx l (k+1) (by omega),T.δ_apply,T.atom_row _ _ _ (by omega),T.V_succ,
    T.atom_ne _ (Or.inl e),map_zero,add_zero,sub_self]

lemma shrink (pre : Earlier T i) (hn : n < i+j) (k : ℕ) (hk : k ≤ n) (x : T.slice n)
    (hδ : Below (T:=T) (T.δ x.val) j) (h : Below (T:=T) x.val k) :
    ∃ z : T.slice n, T.δ z.val = T.δ x.val ∧ Below (T:=T) z.val (j-1) := by
  induction k generalizing x with
  | zero => exact ⟨x,rfl,fun a b hb => h a b (by omega)⟩
  | succ k ih =>
    by_cases hj : j ≤ k+1
    · obtain ⟨z,hz⟩ := step pre hn hj x.property hδ h hk
      have ez := T.δ_mem z.val z.property
      rw [show n-1+1 = n by omega] at ez
      let y : T.slice n := ⟨x.val - T.δ z.val,(T.slice n).sub_mem x.property ez⟩
      have hd : T.δ y.val = T.δ x.val := by
        change T.δ (x.val - T.δ z.val) = _
        rw [map_sub,T.δ_δ,sub_zero]
      obtain ⟨u,hu,hu'⟩ := ih (by omega) y (by rw [hd]; exact hδ) hz
      exact ⟨u,hu.trans hd,hu'⟩
    · exact ⟨x,rfl,fun a b hb => h a b (by omega)⟩

theorem lower (pre : Earlier T i) (hn : n < i+j) (x : T.slice n)
    (hδ : Below (T:=T) (T.δ x.val) j) :
    ∃ z : T.slice n, T.δ z.val = T.δ x.val ∧ Below (T:=T) z.val (j-1) :=
  shrink pre hn n le_rfl x hδ (fun a b hb => x.property a b (by omega))

end IsoComm.V23.Taut.Descent
