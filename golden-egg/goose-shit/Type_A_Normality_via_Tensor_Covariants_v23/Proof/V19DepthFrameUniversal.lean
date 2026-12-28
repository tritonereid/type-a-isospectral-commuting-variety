import Proof.V19DepthFrameDensity
import Proof.V19DepthFrameRank

/-! # The universal property of normalized affine Hilbert charts -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

variable {n m : ℕ} {S : Finset (Fin (count n m))} {a : ↥S}
variable {T : Type*} [CommRing T] [Algebra ℂ T]

namespace Table

theorem bijective (E : Table a T) (hg : E.Generated) (f : T →ₐ[ℂ] A S)
    (hf : E.Over f) : Function.Bijective f := by
  have : Algebra.Smooth ℂ (A S) := smooth_base S ⟨_,a.property⟩
  have := E.finite hg
  exact ⟨force_injective f (E.surj hf) (2*(m+n)) (chart_lower a)
    (fun F _ _ _ _ => E.upper hg F) (fun b => E.closed_points hf b hg),E.surj hf⟩

def graph (E : Table a T) : ((standard a).prod E).hull ≃ₐ[ℂ] A S :=
  AlgEquiv.ofBijective E.proj
    (((standard a).prod E).core.bijective (((standard a).prod E).core_generated) _ E.proj_over)

def toPoint (E : Table a T) : A S →ₐ[ℂ] T :=
  ((AlgHom.snd ℂ (A S) T).comp ((standard a).prod E).hull.val).comp E.graph.symm.toAlgHom

lemma graph_toPoint (E : Table a T) (u : ((standard a).prod E).hull) :
    E.toPoint (E.graph u) = u.val.2 := by
  change (E.graph.symm (E.graph u)).val.2 = _
  rw [AlgEquiv.symm_apply_apply]

lemma toPoint_col (E : Table a T) (p q : ℕ) (i : Fin m) :
    E.toPoint (Smooth.col a p q i) = E.D.c p q i :=
  E.graph_toPoint (((standard a).prod E).core.D.c p q i)

lemma toPoint_x (E : Table a T) (i : Fin n) : E.toPoint (sx S i) = E.x i :=
  E.graph_toPoint (((standard a).prod E).core.x i)

lemma toPoint_y (E : Table a T) (i : Fin n) : E.toPoint (sy S i) = E.y i :=
  E.graph_toPoint (((standard a).prod E).core.y i)

end Table

theorem hom_ext (a : ↥S) {f g : A S →ₐ[ℂ] T}
    (hc : ∀ p q i, f (Smooth.col a p q i) = g (Smooth.col a p q i))
    (hx : ∀ i, f (sx S i) = g (sx S i)) (hy : ∀ i, f (sy S i) = g (sy S i)) :
    f = g := by
  let C : Subalgebra ℂ (A S) :=
    { carrier := {u | f u = g u}
      zero_mem' := (map_zero f).trans (map_zero g).symm
      one_mem' := (map_one f).trans (map_one g).symm
      add_mem' := fun {u v} hu hv => (map_add f u v).trans
        ((congrArg₂ (· + ·) hu hv).trans (map_add g u v).symm)
      mul_mem' := fun {u v} hu hv => (map_mul f u v).trans
        ((congrArg₂ (· * ·) hu hv).trans (map_mul g u v).symm)
      algebraMap_mem' := fun r => (f.commutes r).trans (g.commutes r).symm }
  have h : C = ⊤ := by
    refine all_mem a C hx hy hc ?_
    intro j
    have hr : f (rat a (box j)) = g (rat a (box j)) := by
      change rat a (box j) ∈ C
      rw [rat_det]
      exact det_mem C _ fun _ _ => hc _ _ _
    have hu : IsUnit (f (rat a (box j))) := IsUnit.map f
      (isUnit_iff_exists_inv.mpr ⟨rat j (box a),by rw [rat_mul,rat_self]⟩)
    change f (rat j (box a)) = g (rat j (box a))
    apply hu.mul_right_cancel
    rw [← map_mul,hr,← map_mul,rat_mul,rat_self,map_one,map_one]
  ext u
  change u ∈ C
  rw [h]
  exact Algebra.mem_top

/-- A normalized commuting frame with invertible transition determinants and
arbitrary spectator coordinates determines a unique chart point over any
commutative complex algebra, including nonreduced test rings. -/
theorem universal (a : ↥S) (D : Data m T) (h : D.Plus a) (x y : Fin n → T) :
    ∃! f : A S →ₐ[ℂ] T, (∀ p q i, f (Smooth.col a p q i) = D.c p q i) ∧
      (∀ i, f (sx S i) = x i) ∧ ∀ i, f (sy S i) = y i := by
  let E := Table.specialize D h x y
  refine ⟨E.toPoint,⟨E.toPoint_col,E.toPoint_x,E.toPoint_y⟩,?_⟩
  rintro f ⟨hc,hx,hy⟩
  exact hom_ext a (fun p q i => (hc p q i).trans (E.toPoint_col p q i).symm)
    (fun i => (hx i).trans (E.toPoint_x i).symm)
    (fun i => (hy i).trans (E.toPoint_y i).symm)

end IsoComm.V19.Hilb.Frame

