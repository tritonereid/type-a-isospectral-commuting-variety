import Proof.V23McKayLocalExtension

/-! # Exactness of the Čech cube of local maps into injective sheaves -/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric.Local
open AlgebraicGeometry CategoryTheory Scheme.Modules Cech.Direct Cx
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000

variable {X : Scheme.{0}} {t : ℕ}

theorem cube_exact (T M : X.Modules) [Injective M] (U : Fin t → X.Opens) :
    Exact (cube T M U) := by
  apply Extends.exact
  intro D j A x hx
  let V (i : ↥A) := face (⊤ : X.Opens) U (insert i.val D)
  obtain ⟨g,hg,hg'⟩ := extend_global (T:=T) (M:=M) V
      (V:=face ⊤ U (insert j D)) x (by
    intro i L p hL s
    have h : L ≤ face ⊤ U (insert i.val (insert j D)) := by
      rw [face_insert]
      unfold V at hL
      rw [face_insert] at hL
      exact le_inf (hL.trans inf_le_left) p
    exact congrArg (fun f : Local T M (face ⊤ U (insert i.val (insert j D))) =>
      f.app h s) (hx _ i.property))
  exact ⟨global g (face ⊤ U D),hg,fun i hi => hg' ⟨i,hi⟩⟩

theorem cube_inj (T M : X.Modules) (U : Fin t → X.Opens)
    (hc : ⊤ ≤ iSup U) : Function.Injective ((cube T M U).d 0) := by
  intro f g hfg
  funext D
  rw [initial_unique D]
  apply ext
  intro L hL s
  let V (i : Fin t) := L ⊓ face (⊤ : X.Opens) U (vertex i).val
  have hV : L ≤ iSup V := by
    unfold V
    rw [← inf_iSup_eq]
    exact le_inf le_rfl (le_top.trans (vertex_cover U hc))
  refine local_eq (M:=M) V (fun _ => inf_le_left) hV ?_
  intro i
  have e := congrFun hfg (vertex i)
  rw [d_vertex,d_vertex] at e
  let f' : Local T M (face ⊤ U ∅) := f (initial t)
  let g' : Local T M (face ⊤ U ∅) := g (initial t)
  let p : V i ≤ L := inf_le_left
  let q : V i ≤ face ⊤ U (vertex i).val := inf_le_right
  exact (f'.property hL p s).symm.trans ((congrArg
    (fun k : Local T M (face ⊤ U (vertex i).val) => k.app q (raw T p s)) e).trans
      (g'.property hL p s))

def homCube (T : X.Modules) (U : Fin t → X.Opens) (hc : ⊤ ≤ iSup U) :
    IsoComm.V23.McKay.HomCube T t where
  cube M := cube T M U
  map f := toCube T U f
  comp _ _ _ _ := rfl
  zero _ _ _ _ := rfl
  empty M := topEquiv T M (face_empty U).ge
  empty_map _ _ := rfl
  exact M _ := cube_exact T M U
  inj M _ := cube_inj T M U hc

end IsoComm.V19.Hilb.Geometric.Local
