import Proof.RowEnvelope

/-!
# Depth two on the multiple-origin locus in determinant degree one

Given degree-one interpolation at n points and arbitrary colours, the
quotient obtained by inserting one Koszul relation has depth at least two
at any prime with two or more origin labels. The endomorphism constructed
by partial contraction makes the top projected term a local retract of a
module with twice the number of origin labels as depth bound.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Acyclic Independent

variable {n r q d : ℕ} {a b : Fin r}

lemma envelope_retract (p : Ideal (Coeff n)) [hp : p.IsPrime]
    {D c : Coeff n} (hd : D ∉ p) (hc : c ∉ p)
    (M : Submodule (Coeff n) (PolyR n r)) (e : Module.End (Coeff n) M)
    (he : ∀ x, e (e x) = c • e x) (h : ∀ x, (e x).val ∈ envelope (origins p) D M) :
    ((countOrigins p + countOrigins p : ℕ) : ℕ∞) ≤ localDepth p (LinearMap.range e) := by
  let N := envelope (origins p) D M
  have hm (x : LinearMap.range e) : x.val.val ∈ N := by
    obtain ⟨_,x,rfl⟩ := x;exact h x
  let f := (M.subtype.comp (LinearMap.range e).subtype).codRestrict N hm
  let g : N →ₗ[Coeff n] M := (D • N.subtype).codRestrict M
    (fun x => envelope_clear _ _ _ _ x.property)
  refine (envelope_depth p D M).trans (local_depth_retract p f (e.rangeRestrict.comp g)
    (c := D*c) (fun hz => (hp.mem_or_mem hz).elim hd hc) ?_)
  rintro ⟨_,x,rfl⟩
  apply Subtype.ext
  change e (D • e x) = (D*c) • e x
  rw [map_smul,he,mul_smul]

namespace Contraction
variable {H : Contraction n}

theorem Separates.top_depth {p : Ideal (Coeff n)} [hp : p.IsPrime]
    (h : H.Separates (origins p)) (hd : H.D ∉ p) (hab : a ≠ b)
    (hI : Interpolation n (r+countOrigins p) 1) :
    ((countOrigins p + countOrigins p : ℕ) : ℕ∞) ≤
      localDepth p ((H.projection h.toSelects 1 hab).term (countOrigins p)) := by
  let E := H.projection h.toSelects 1 hab
  refine envelope_retract p hd (c := H.D ^ (n*1))
    (fun h' => hd (hp.mem_of_pow_mem _ h'))
    ((products n 1 a b).term (countOrigins p)) (E.e _) (E.square _) ?_
  intro x z hz
  let f := frame hab (countOrigins p)
  have hx : Form 1 f.u x.val := ⟨x.property.1,x.property.2.1,x.property.2.2⟩
  have he := shifted_form h hI (H.T_form f 1 hx) rfl (h.toSelects.trim_T f x.val) z hz
  exact ⟨he.generated,he.linear,he.alt⟩

end Contraction

theorem originDepth_one (h : Interpolation n r 1) : OriginDepth n r 1 :=
  YRegular.originDepth (interpolation_regular h)

theorem products_acyclic_one (h : ∀ k, Interpolation n k 1) (hab : a ≠ b) :
    Conclusion (products n 1 a b).K (products n 1 a b).differential (originUnion n)
      (Profile (originUnion n) countOrigins) :=
  products_acyclic_origins n 1 hab (fun _ => originDepth_one (h _))

/-- Depth at every prime containing the two coordinates of at least two
distinct labels. -/
theorem depth_two_origins (hI : ∀ k, Interpolation n k 1) (hab : a ≠ b)
    (p : Ideal (Coeff n)) [hp : p.IsPrime] (ht : 2 ≤ countOrigins p) :
    2 ≤ localDepth p ((products n 1 a b).K 0 ⧸
      LinearMap.range ((products n 1 a b).differential 0)) := by
  obtain ⟨H,hd,h⟩ := Contraction.exists_separator p
  let E := H.projection h.toSelects 1 hab
  apply E.depth_two p (fun h' => hd (hp.mem_of_pow_mem _ h')) (countOrigins p)
    (products_acyclic_one hI hab).exact (H.projection_base h.toSelects _ hab)
    (H.projection_top h.toSelects _ hab)
  · intro i hi
    have hm := originDepth_one (hI (r+i)) p (by omega)
    have hk : ((i+2 : ℕ) : ℕ∞) ≤ localDepth p (generated n (r+i) 1) :=
      le_trans (ENat.natCast_le_natCast.mpr (by omega)) hm
    exact le_trans hk (depth_retract _ _ _
      (localized_retract p.primeCompl _ _ (retraction_inclusion n 1 a b i)))
  · exact le_trans (ENat.natCast_le_natCast.mpr (by omega)) (h.top_depth hd hab (hI _))

end IsoComm.Chart.Row
