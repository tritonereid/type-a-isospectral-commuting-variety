import Proof.V24TautMark

/-!
# Exactness of the marked resolution on chart intersections

The augmented row is the tensor resolution by quotient families.
Relative extension is supplied by ordered interpolation. Its degree-zero
kernel is the product of the incident ideals, via the intersection formula.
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

open V19.Cech.Direct

theorem row_extension (hS : S.Nonempty) : Extends (row S) := by
  intro D j A x hx
  obtain ⟨x,rfl⟩ := mk_surj _ _ x
  obtain ⟨y,hy,h⟩ := interpolate (i := j) ⟨_,hS.choose_spec⟩ x
  refine ⟨mk D y,?_,fun i hi => ?_⟩
  · change mk (insert j D) y = mk (insert j D) x
    apply Eq.symm
    refine (Quotients.eq_iff _ _).mpr (mono S (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self _ _)) ?_)
    rwa [single]
  · change mk (insert i D) y = 0
    rw [mk_zero]
    refine h _ ?_
    rw [Finset.insert_comm]
    exact (mk_zero _).mp (hx i hi)

theorem row_exact (hS : S.Nonempty) : Exact (row S) :=
  (row_extension hS).exact

def start (x : U S) : (row S).Term 0 := fun D => mk D.val x

lemma start_surj (S : Finset (Fin (count m n))) :
    Function.Surjective (start (S := S)) := by
  intro y
  obtain ⟨x,hx⟩ := mk_surj S ∅ (y (emptyIndex m))
  refine ⟨x,?_⟩
  funext E
  rw [only_empty E]
  exact hx

lemma start_inj (S : Finset (Fin (count m n))) :
    Function.Injective (start (S := S)) := by
  intro x y h
  have e : mk ∅ x = mk ∅ y := congrFun h (emptyIndex m)
  rw [mk,Quotients.eq_iff,empty] at e
  exact sub_eq_zero.mp e

lemma start_single (x : U S) (k : Fin m) :
    (row S).d 0 (start x) (oneIndex k) = mk {k} x := by
  rw [d_single]
  rfl

theorem start_closed (hS : S.Nonempty) (x : U S) :
    (row S).d 0 (start x) = 0 ↔ x ∈ idealProduct S Finset.univ := by
  rw [Interpolation.mem_product ⟨_,hS.choose_spec⟩]
  constructor
  · intro h k _
    have e := congrFun h (oneIndex k)
    rw [start_single] at e
    change mk {k} x = 0 at e
    rw [mk_zero,single] at e
    exact e
  · intro h
    funext E
    obtain ⟨k,rfl⟩ := only_single E
    rw [start_single]
    change mk {k} x = 0
    rw [mk_zero,single]
    exact h k (Finset.mem_univ k)

abbrev Sec (S : Finset (Fin (count m n))) := ↥(sections S Finset.univ)
def secVal (x : Sec S) : U S := ⟨x.val,reg_section x.property⟩

def rowStart (x : Sec S) : (row S).Term 0 := start (secVal x)

lemma rowStart_inj (S : Finset (Fin (count m n))) :
    Function.Injective (rowStart (S := S)) := fun _ _ h =>
  Subtype.ext (congrArg (fun u : U S => u.val) (start_inj S h))

lemma rowStart_closed (hS : S.Nonempty) (x : Sec S) :
    (row S).d 0 (rowStart x) = 0 :=
  (start_closed hS _).mpr ((in_ideal _).mp x.property)

lemma rowStart_surj (hS : S.Nonempty) (y : (row S).Term 0) (hy : (row S).d 0 y = 0) :
    ∃ x : Sec S, rowStart x = y := by
  obtain ⟨x,rfl⟩ := start_surj S y
  exact ⟨⟨x.val,(in_ideal x).mpr ((start_closed hS _).mp hy)⟩,rfl⟩

end IsoComm.V23.Taut
