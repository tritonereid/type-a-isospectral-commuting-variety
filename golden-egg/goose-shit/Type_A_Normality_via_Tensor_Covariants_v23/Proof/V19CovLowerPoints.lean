import Proof.V19DepthCurveSlope

/-!
# Independent parameters in a curvilinear fiber

Choose a linear coordinate separating the distinct ordered support
points. The interpolation values impose precisely as many conditions as
there are distinct points. The higher coefficients are independent.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Lower
open Matrix MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {c d m : ℕ}

lemma separator [Algebra ℂ k] (x y : Fin m → k) :
    ∃ t : ℂ, ∀ i j, x i + algebraMap ℂ k t * y i = x j + algebraMap ℂ k t * y j →
      y i = y j := by
  let b : Fin m × Fin m → k := fun p => (x p.2 - x p.1) / (y p.1 - y p.2)
  obtain ⟨t,ht⟩ := ((Set.finite_range b).preimage
    (algebraMap ℂ k).injective.injOn).exists_notMem
  refine ⟨t,fun i j h => ?_⟩
  by_contra he
  apply ht
  refine ⟨(i,j),?_⟩
  change (x j - x i) / (y i - y j) = _
  apply (div_eq_iff (sub_ne_zero.mpr he)).mpr
  linear_combination -h

lemma solve {A : Type} [CommRing A] (f : k →+* A) (x : Fin c → k)
    (hx : Function.Injective x) (y : Fin c → A) :
    ∃ z : Fin c → A, ∀ i, ∑ j, f (x i) ^ j.val * z j = y i := by
  have hu : IsUnit (f.mapMatrix (vandermonde x)) := by
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)).map f
  obtain ⟨z,hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) y
  refine ⟨z,fun i => ?_⟩
  simpa only [mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,
    vandermonde_apply,map_pow] using congrFun hz i

lemma solve_all {A ι : Type} [CommRing A] [Fintype ι] (f : k →+* A) (x : ι → k)
    (hc : (Finset.univ.image x).card = c) (y : ι → A)
    (hy : ∀ i j, x i = x j → y i = y j) :
    ∃ z : Fin c → A, ∀ i, ∑ j, f (x i) ^ j.val * z j = y i := by
  let s := Finset.univ.image x
  let e : Fin c ≃ s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hc)).symm
  choose u hu using fun i : Fin c =>
    (show ∃ a : ι, x a = (e i).val by simpa only [s,Finset.mem_image,Finset.mem_univ,true_and] using (e i).property)
  have ht : Function.Injective (x ∘ u) := by
    intro i j h
    apply e.injective
    exact Subtype.ext ((hu i).symm.trans (h.trans (hu j)))
  obtain ⟨z,hz⟩ := solve f _ ht (y ∘ u)
  refine ⟨z,fun i => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have he : x (u j) = x i := (hu j).trans (congrArg Subtype.val hj)
  rw [← he,← hy _ _ he]
  exact hz j

lemma parameters {ι : Type} [Fintype ι] (x y : ι → k)
    (hx : (Finset.univ.image x).card = c) (hy : ∀ i j, x i = x j → y i = y j)
    (hm : c+d=m) :
    ∃ z : Fin m → MvPolynomial (Fin d) k,
      (∀ i, ∑ j, C (x i) ^ j.val * z j = C (y i)) ∧
      ∀ l : Fin d, ∃ j, z j = X l := by
  subst m
  let v (i : ι) : MvPolynomial (Fin d) k :=
    C (y i) - ∑ l : Fin d, C (x i) ^ (c + l.val) * X l
  obtain ⟨z,hz⟩ := solve_all C x hx v (fun i j he => by simp only [v,hy i j he,he])
  refine ⟨Fin.append z X,fun i => ?_,fun l => ⟨Fin.natAdd c l,Fin.append_right _ _ _⟩⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Fin.append_left,Fin.append_right,hz,v,sub_add_cancel]

end IsoComm.V19.Hilb.Lower
