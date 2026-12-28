import Proof.V24TautApply
import Proof.V24TautEarlier

/-!
# The empty Hilbert scheme of points

For length zero the Hilbert scheme is a single point. There is one
determinant chart, every ratio is one, and there are no positive Čech
terms. This also treats nonempty sets of active marks in length zero.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

lemma inc_zero_surj (S : Finset (Fin (count m 0))) : Function.Surjective (inc S) := by
  have aux (x : K m 0) (hx : x ∈ ordered m 0 S) : ∃ p, embed m 0 p = x := by
    induction hx using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨i,_,b,rfl⟩ := h
      let a := index m 0 i
      have ha : embed m 0 (delta m a.val) ≠ 0 := mt embed_zero.mp a.property
      exact ⟨1,by rw [ratio,Subsingleton.elim b a.val,map_one,div_self ha]⟩
    | algebraMap f => exact ⟨f,rfl⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨p,rfl⟩ := hx
      obtain ⟨q,rfl⟩ := hy
      exact ⟨p+q,map_add _ _ _⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨p,rfl⟩ := hx
      obtain ⟨q,rfl⟩ := hy
      exact ⟨p*q,map_mul _ _ _⟩
  intro x
  obtain ⟨p,hp⟩ := aux x x.property
  exact ⟨p,Subtype.ext hp⟩

lemma chart_zero_surj (S : Finset (Fin (count m 0))) (D : Finset (Fin m)) :
    Function.Surjective (graphPull S D) := by
  intro x
  obtain ⟨x,rfl⟩ := mk_surj S D x
  obtain ⟨p,rfl⟩ := inc_zero_surj S x
  obtain ⟨p,rfl⟩ := (exchange 0 m).surjective p
  exact ⟨polyPack 0 D p,rfl⟩

lemma chart_vertex (n m : ℕ) : Nonempty (Cell (count m n) 1) :=
  ⟨oneIndex ((index m n).symm (Classical.arbitrary _))⟩

lemma length_zero (D : Finset (Fin m)) : (columns 0 m).Acyclic D := by
  have hc : count m 0 = 1 := Fintype.card_eq_one_iff.mpr
    ⟨Classical.arbitrary _,fun _ => Subsingleton.elim _ _⟩
  constructor
  · intro x _
    obtain ⟨S⟩ := chart_vertex 0 m
    obtain ⟨p,hp⟩ := chart_zero_surj S.val D (x S)
    refine ⟨p,?_⟩
    funext T
    have hs (U : Cell (count m 0) 1) : U.val = Finset.univ :=
      Finset.eq_univ_of_card U.val (by rw [U.property,Fintype.card_fin,hc])
    rw [show T = S from Subtype.ext ((hs T).trans (hs S).symm)]
    exact hp
  · intro j x _
    refine ⟨0,?_⟩
    funext S
    have h := Finset.card_le_univ S.val
    rw [S.property,Fintype.card_fin,hc] at h
    omega

end IsoComm.V23.Taut
