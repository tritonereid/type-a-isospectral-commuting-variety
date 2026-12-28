import Proof.V19CxFrameBoxes

/-!
# Extending ordered chart functions when spectator coordinates are added
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open Coloring Cx

def insertCoords (n m : ℕ) : CoordIndex 0 m → CoordIndex n m :=
  Sum.elim (Sum.elim Fin.elim0 Fin.elim0) Sum.inr

lemma insertCoords_injective (n m : ℕ) : Function.Injective (insertCoords n m) := by
  rintro ((j|j)|i) ((k|k)|l) h
  all_goals first | exact Fin.elim0 j | exact Fin.elim0 k | exact congrArg Sum.inr (Sum.inr.inj h)

def insertR (n m : ℕ) : R 0 m →ₐ[ℂ] R n m :=
  MvPolynomial.rename (insertCoords n m)

lemma insertR_injective (n m : ℕ) : Function.Injective (insertR n m) :=
  MvPolynomial.rename_injective _ (insertCoords_injective n m)

lemma insertR_px (n : ℕ) (j : Fin m) : insertR n m (px 0 j) = px n j := rename_X _ _

lemma insertR_py (n : ℕ) (j : Fin m) : insertR n m (py 0 j) = py n j := rename_X _ _

lemma insertR_perm (n : ℕ) (σ : Orderings m) (p : R 0 m) :
    insertR n m (qPoly σ p) = qPoly σ (insertR n m p) := by
  suffices h : (insertR n m).comp (qPoly σ) = (qPoly σ).comp (insertR n m)
    from DFunLike.congr_fun h p
  apply MvPolynomial.algHom_ext
  rintro ((j|j)|(j|j))
  · exact Fin.elim0 j
  · exact Fin.elim0 j
  · change insertR n m (qPoly σ (px _ j)) = qPoly σ (insertR n m (px _ j))
    rw [q_px,insertR_px,insertR_px,q_px]
  · change insertR n m (qPoly σ (py _ j)) = qPoly σ (insertR n m (py _ j))
    rw [q_py,insertR_py,insertR_py,q_py]

lemma insertR_delta (n : ℕ) (b : Box m) : insertR n m (delta 0 b) = delta n b := by
  let f := (insertR n m).toRingHom
  have he : f.mapMatrix (evalMatrix 0 b) = evalMatrix n b := by
    ext k j : 1
    change insertR n m (evalMatrix 0 b k j) = _
    simp only [evalMatrix,Matrix.of_apply,map_mul,map_pow,insertR_px,insertR_py]
  change f _ = _
  rw [delta,RingHom.map_det,he]
  rfl


def insertK (n m : ℕ) : K 0 m →+* K n m :=
  IsFractionRing.map (j := (insertR n m).toRingHom) (insertR_injective n m)

lemma insertK_embed (n : ℕ) (p : R 0 m) :
    insertK n m (embed 0 m p) = embed n m (insertR n m p) :=
  by simp [insertK,IsFractionRing.map,embed]

lemma insertK_perm (n : ℕ) (σ : Orderings m) (p : K 0 m) :
    insertK n m (perm 0 σ p) = perm n σ (insertK n m p) := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (R 0 m) p
  simp only [map_div₀,perm_embed,insertK_embed,insertR_perm]

lemma insertK_ratio (a : ↥S) (b : Box m) :
    insertK n m (ratio b (index 0 m (erasePoints a).val)) = ratio b (index n m a.val) := by
  have he : (index 0 m (erasePoints a).val).val = (index n m a.val).val := erase_box a
  simp only [ratio,map_div₀,insertK_embed,insertR_delta,he]

lemma insertK_ordered (x : K 0 m) (h : x ∈ ordered 0 m (bare S)) :
    insertK n m x ∈ ordered n m S := by
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨j,hj,b,rfl⟩ := h
    obtain ⟨a,e⟩ := erase_surj S ⟨j,hj⟩
    have he := insertK_ratio a b
    rw [e] at he
    rw [he]
    exact ratio_mem b a.property
  | algebraMap f => rw [insertK_embed]; exact poly_mem _ _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end IsoComm.V19.Hilb.Frame

