import Proof.V19DepthCurveCollapse

/-! # Testing the diagonal ideals by polynomial specialization -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
variable {n m : ℕ} (rep : Fin m → Fin m) (D : Finset (Fin m))

lemma mem_criterion {A : Type*} [CommRing A] [Algebra ℂ A]
    (hr : ∀ i ∈ D, rep i ∉ D) (e : A ≃ₐ[ℂ] R n m) (d : Fin m → A)
    (hd : ∀ i, e (d i) = dx n rep i) (f : A) :
    f ∈ Ideal.span (d '' ↑D) ↔ closeX rep D n (e f) = 0 := by
  constructor
  · have h : Ideal.span (d '' ↑D) ≤
        RingHom.ker ((closeX rep D n).toRingHom.comp e.toRingHom) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change closeX rep D n (e (d i)) = 0
      rw [hd,dx,map_sub,closeX_px,closeX_px,root_eq rep D hr hi,sub_self]
    exact fun hf => h hf
  · intro hf
    let q := Ideal.Quotient.mk (Ideal.span (d '' ↑D))
    let φ := q.comp e.symm.toRingHom
    have hφ : ∀ i ∈ D, φ (dx n rep i) = 0 := by
      intro i hi
      change q (e.symm (dx n rep i)) = 0
      rw [← hd,AlgEquiv.symm_apply_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,hi,rfl⟩)

    have hh := factorX rep D φ hφ (e f)
    rw [hf,map_zero] at hh
    change 0 = q (e.symm (e f)) at hh
    rw [AlgEquiv.symm_apply_apply] at hh
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh.symm

lemma mem_J_iff (hr : ∀ i ∈ D, rep i ∉ D) (f : U (xs n m)) :
    f ∈ J (xs n m) rep D ↔ closeX rep D n (isoX n m f) = 0 :=
  mem_criterion rep D hr (isoX n m) (fun i => inc (xs n m) (dx n rep i))
    (fun i => by simp [dx]) f

lemma mem_I_iff (hr : ∀ i ∈ D, rep i ∉ D) (f : U (ys n m)) :
    f ∈ I (ys n m) rep D ↔ closeX rep D n (isoY n m f) = 0 :=
  mem_criterion rep D hr (isoY n m) (fun i => inc (ys n m) (dy n rep i))
    (fun i => by simp [dy,dx,isoY_inc]) f

lemma mem_pair (p : R n m) (h : closeBoth rep D n p = 0) :
    p ∈ Ideal.span (dy n rep '' ↑D ∪ dx n rep '' ↑D) := by
  let q := Ideal.Quotient.mk (Ideal.span (dy n rep '' ↑D ∪ dx n rep '' ↑D))
  have hx : ∀ i ∈ D, q (dx n rep i) = 0 := fun i hi =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i,hi,rfl⟩))
  have hy : ∀ i ∈ D, q (dy n rep i) = 0 := fun i hi =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i,hi,rfl⟩))

  have hh := factorBoth rep D q hx hy p
  rw [h,map_zero] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh.symm

theorem inject_y_ideal (hr : ∀ i ∈ D, rep i ∉ D) (p : R n m)
    (hp : inc (ys n m) p ∈ I (ys n m) rep D) :
    p ∈ Ideal.span (dy n rep '' ↑D ∪ dx n rep '' ↑D) := by
  rw [mem_I_iff rep D hr,isoY_inc,closeX_param,closeBoth_swap,
    map_eq_zero_iff _ (param_inj n m),map_eq_zero_iff _ (swap n m).injective] at hp
  exact mem_pair rep D p hp

theorem inject_x_ideal (hr : ∀ i ∈ D, rep i ∉ D) (p : R n m)
    (hp : inc (xs n m) p ∈ J (xs n m) rep D) :
    p ∈ Ideal.span (dy n rep '' ↑D ∪ dx n rep '' ↑D) := by
  rw [mem_J_iff rep D hr,isoX_inc,closeX_param,map_eq_zero_iff _ (param_inj n m)] at hp
  exact mem_pair rep D p hp

end IsoComm.V19.Hilb.Curve
