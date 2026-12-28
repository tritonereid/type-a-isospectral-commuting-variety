import Proof.RowStep

/-!
# Cross terms of the alternating extension

After inserting the relation in the new slot, each transposition produces
a derivative of the original form with a specified old slot already closed.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Equiv

variable {n r q d : ℕ} {P : PolyR n r}

namespace Frame

variable (f : Frame r q) (i : Fin q)

def plug : Rows n r r :=
  fun k j => if k = f.u i then rel f.a f.b j else v k j

def exchanged : Rows n (r+1) r :=
  fun k j => subst (relation f.a f.b) (exchange (f.u i).castSucc (Fin.last r) k j)

@[simp] lemma exchanged_cast (k : Fin r) (j : Fin n) :
    f.exchanged i k.castSucc j = f.plug i k j := by
  by_cases h : k = f.u i
  · subst k; simp [exchanged, exchange, plug, rel]
  simp [exchanged, exchange, plug, swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne h)
    (Fin.castSucc_ne_last k), h]

@[simp] lemma exchanged_last (j : Fin n) :
    f.exchanged i (Fin.last r) j = v (f.u i) j := by
  simp [exchanged, exchange]

lemma plug_relation_exchange (P : PolyR n (r+1)) :
    subst (f.plug i) (subst (relation f.a f.b)
      (subst (exchange (f.u i).castSucc (Fin.last r)) P)) =
    subst (f.plug i) (subst (relation f.a f.b) P) := by
  let F := (subst (n := n) (f.plug i)).comp (subst (relation f.a f.b))
  have he : F.comp (subst (exchange (f.u i).castSucc (Fin.last r))) = F := by
    apply MvPolynomial.algHom_ext
    rintro (⟨k,j⟩|z)
    · change F (subst (exchange (f.u i).castSucc (Fin.last r)) (v k j)) = F (v k j)
      rw [subst_v]
      by_cases hk : k = (f.u i).castSucc
      · subst k; simp [F, exchange, plug, rel, (f.left i).symm, (f.right i).symm]
      by_cases hz : k = Fin.last r
      · subst k; simp [F, exchange, plug, rel, (f.left i).symm, (f.right i).symm]
      rw [exchange, swap_apply_of_ne_of_ne hk hz]
    · rw [AlgHom.comp_apply, subst_eig]
  exact DFunLike.congr_fun he P

lemma plug_boundary {P : PolyR n (r+1)} (hp : Form d (nextSlots f.u) P) :
    subst (f.plug i) (subst (relation f.a f.b) P) = 0 := by
  have he := hp.alt i.castSucc (Fin.last q) (Fin.castSucc_ne_last i)
  rw [next_cast, next_last] at he
  have h := f.plug_relation_exchange i P
  rw [he, map_neg, map_neg] at h
  exact neg_eq_self.mp h

end Frame

namespace Contraction

variable (H : Contraction n) (s : ℂ) (f : Frame r q)

def plugged (i : Fin q) : Rows n r r :=
  fun k j => if k = f.u i then includeCoeff r (H.M s j) * rel f.a f.b j else H.T s f k j

lemma plug_T (i : Fin q) (k : Fin r) (j : Fin n) :
    subst (f.plug i) (H.T s f k j) = H.plugged s f i k j := by
  by_cases hk : k = f.u i
  · subst k; simp [plugged, Frame.plug, subst_coeff]
  by_cases ha : k = f.a
  · subst k; simp [T, rows, plugged, Frame.plug, rel, hk, (f.right i).symm, subst_coeff]
  by_cases hb : k = f.b
  · subst k; simp [T, rows, plugged, Frame.plug, rel, hk, ha, (f.left i).symm, subst_coeff]
  simp [T, rows, plugged, Frame.plug, hk, ha, hb, subst_coeff]

lemma subst_lifted (g : Rows n (r+1) r) (i : Fin r) (j : Fin n) :
    subst g (H.lifted s f i.castSucc j) =
      subst (fun k => g k.castSucc) (H.T s f i j) := by
  by_cases ha : i = f.a
  · subst i; simp [T, lifted, rows, rel, subst_coeff]
  by_cases hb : i = f.b
  · subst i; simp [T, lifted, rows, rel, ha, subst_coeff]
  simp [T, lifted, rows, ha, hb, subst_coeff]

lemma subst_lifted_last (g : Rows n (r+1) r) (j : Fin n) :
    subst g (H.lifted s f (Fin.last r) j) = includeCoeff r (H.U j) * g (Fin.last r) j := by
  simp [lifted, rows, (Fin.castSucc_ne_last _).symm, subst_coeff]

lemma subst_polarized (g : Rows n (r+1) r) (P : PolyR n r) :
    subst g (H.polarized s f P) =
      slope (base (fun k j => subst (fun l => g l.castSucc) (H.T s f k j)))
        (H.tangent f (g (Fin.last r))) P := by
  have he (i : Fin r) : subst g (subst (H.lifted s f) (polar i P)) =
      slope (base (fun k j => subst (fun l => g l.castSucc) (H.T s f k j)))
        (oneRow i (fun j => includeCoeff r (H.U j) * g (Fin.last r) j)) P := by
    rw [← AlgHom.comp_apply, subst_comp, subst_polar, slope_row]
    simp only [H.subst_lifted, H.subst_lifted_last]
  rw [polarized, map_sub, subst_smul, he, he, tangent, slope_sub_direction,
    slope_smul_direction, smul_eq]

lemma subst_main (P : PolyR n r) :
    subst (relation f.a f.b) (H.polarized s f P) =
      slope (base (H.T s f)) (H.tangent f (rel f.a f.b)) P := by
  have hv : subst (n := n) (fun k => relation f.a f.b k.castSucc) =
      AlgHom.id ℂ (PolyR n r) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|z)
    · exact (subst_v _ i j).trans (relation_cast _ _ _ _)
    · exact subst_eig _ _
  have he : relation (n := n) f.a f.b (Fin.last r) = rel f.a f.b :=
    funext fun j => relation_last _ _ j
  rw [subst_polarized,hv,he]
  rfl

lemma subst_cross (i : Fin q) (P : PolyR n r) :
    subst (relation f.a f.b)
      (subst (exchange (f.u i).castSucc (Fin.last r)) (H.polarized s f P)) =
      slope (base (H.plugged s f i)) (H.tangent f (v (f.u i))) P := by
  rw [← AlgHom.comp_apply, subst_comp]
  change subst (f.exchanged i) _ = _
  have he : (fun k => f.exchanged (n := n) i k.castSucc) = f.plug i :=
    funext fun k => funext fun j => f.exchanged_cast i k j
  have hz : f.exchanged (n := n) i (Fin.last r) = v (f.u i) :=
    funext fun j => f.exchanged_last i j
  rw [subst_polarized, he, hz]
  simp only [H.plug_T]

end Contraction
end IsoComm.Chart.Row
