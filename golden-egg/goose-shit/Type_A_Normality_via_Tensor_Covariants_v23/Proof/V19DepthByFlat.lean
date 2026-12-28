import Proof.V19DepthLemma45
import Proof.V19DepthPlaneY

/-!
# A depth criterion for the Hilbert chart sections in Lemma 4.3

For every diagonal, r independent differences of second coordinates form
a regular sequence in the polynomial base. This single sequence works
simultaneously on all modules that are flat over that base.
-/

noncomputable section
namespace IsoComm.V19.Stratum
open Hilb Cx Coloring MvPolynomial RingTheory.Sequence Depth Diagonal
variable {n m : ℕ} {α : Type*} (s : Stratum n m α)

lemma byMap_X (i : Label n m) : byMap n m (X i) = X (varY i) := by
  cases i with
  | inl i => exact byMap_z i
  | inr i => exact byMap_p i

def anchors (i : Label n m) : B n m := X (anchor s.label i)

lemma anchors_fixed (i : Label n m) :
    Depth.flip (dependent s.label) s.anchors (s.anchors i) = s.anchors i := by
  simp [anchors]

def equations : List (B n m) :=
  (dependent s.label).toList.map fun i => s.anchors i - X i

lemma equations_mem {p : B n m} (hp : p ∈ s.equations) : byMap n m p ∈ s.diagonal := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  rw [map_sub,anchors,byMap_X,byMap_X,s.diff_Y]
  exact anchor_value _ _

lemma equations_regular : IsWeaklyRegular (B n m) s.equations := by
  let D := dependent s.label
  let e := flipEquiv D s.anchors (fun i _ => s.anchors_fixed i)
  have hr := regular_equiv e.toRingEquiv (regular_vars _ D.nodup_toList)
  rw [List.map_map] at hr
  have he : D.toList.map (e.toRingEquiv ∘ X) = s.equations := by
    refine List.map_congr_left fun i hi => ?_
    have h : i ∈ D := Finset.mem_toList.mp hi
    change e (X i) = _
    rw [show e (X i) = Depth.flip D s.anchors (X i) from rfl,flip_X,ite_eq_left h]
  exact he ▸ hr

variable [DecidableEq α]

lemma label_image : Finset.univ.image s.label = s.points := by
  ext x
  rw [Finset.mem_image,points,Finset.mem_union,mem_zs,mem_ps]
  constructor
  · rintro ⟨i|k,_,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨k,rfl⟩
  · rintro (⟨i,rfl⟩|⟨k,rfl⟩)
    · exact ⟨.inl i,Finset.mem_univ _,rfl⟩
    · exact ⟨.inr k,Finset.mem_univ _,rfl⟩

lemma equations_length : s.equations.length = s.rank := by
  simp [equations,card_dependent,s.label_image,rank,Label]

variable (M : Type) [AddCommGroup M] [Module (B n m) M] [Module (R n m) M]
  [IsScalarTower (B n m) (R n m) M] [Module.Flat (B n m) M]

omit [DecidableEq α] in
lemma regular_of_byFlat : IsWeaklyRegular M (s.equations.map (byMap n m)) :=
  regular_transport (AddEquiv.refl M) _ (fun r x =>
    (IsScalarTower.algebraMap_smul (R n m) r x).symm) (flat_transfer s.equations_regular)

theorem depth_of_byFlat : (s.rank : ℕ∞) ≤ s.diagonal.depth (ModuleCat.of (R n m) M) := by
  have hr := s.regular_of_byFlat M
  have hm : ∀ p ∈ s.equations.map (byMap n m), p ∈ s.diagonal := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact s.equations_mem hq
  simpa only [List.length_map,equations_length] using Acyclic.depth_of_regular
    s.diagonal (ModuleCat.of (R n m) M) _ hm hr

theorem alongDepth_of_byFlat (P : Ideal (R n m)) [P.IsPrime] :
    (s.rank : ℕ∞) ≤ s.alongDepth P M := by
  have hr := s.regular_of_byFlat M
  have hm : ∀ p ∈ s.equations.map (byMap n m),
      algebraMap (R n m) (Localization.AtPrime P) p ∈ s.stalkIdeal P := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact Ideal.mem_map_of_mem _ (s.equations_mem hq)
  simpa only [List.length_map,equations_length] using stalkDepth_of_regular P _ _ hm hr

end IsoComm.V19.Stratum
