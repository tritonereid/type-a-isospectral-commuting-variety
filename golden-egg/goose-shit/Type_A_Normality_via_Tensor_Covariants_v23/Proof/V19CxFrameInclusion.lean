import Proof.V19CxFrameEmbed
import Proof.V19CxFrameSpectator

/-!
# Adding marked coordinates commutes with interpolation and normalization
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open Cx Coloring Procesi

def insertU (S : Finset (Fin (count n m))) : U (bare S) →+* U S :=
  ((insertK n m).comp (ordered 0 m (bare S)).val.toRingHom).codRestrict _
    (fun x => insertK_ordered _ x.property)

lemma insertU_inc (p : R 0 m) : insertU S (inc (bare S) p) = inc S (insertR n m p) :=
  Subtype.ext (insertK_embed n p)

lemma insertU_values (p q : ℕ) (j : Fin m) :
    insertU S (values (bare S) p q j) = values S p q j := by
  change insertU S (inc (bare S) (px 0 j) ^ p * inc (bare S) (py 0 j) ^ q) = _
  rw [map_mul,map_pow,map_pow,insertU_inc,insertU_inc,insertR_px,insertR_py]
  rfl

lemma insertU_mat (a : ↥S) (k j : Fin m) :
    insertU S (mat (erasePoints a) k j) = mat a k j := by
  rw [mat_apply,mat_apply,insertU_values,erase_box]

lemma insertU_coeff (a : ↥S) (p q : ℕ) (j : Fin m) :
    insertU S (Interpolation.coeff (erasePoints a) p q j) = Interpolation.coeff a p q j := by
  suffices h : (insertU S ∘ Interpolation.coeff (erasePoints a) p q) = Interpolation.coeff a p q
    from congrFun h j
  apply Interpolation.injective a
  rw [eval_coeff]
  funext k
  have h := congrArg (insertU S) (sum_coeff (erasePoints a) p q k)
  simp only [map_sum,map_mul,insertU_mat,insertU_values] at h
  exact h

def insertA (S : Finset (Fin (count n m))) : A (bare S) →ₐ[ℂ] A S where
  toFun x := ⟨insertK n m x.val,insertK_ordered _ x.property.1,
    fun σ => by rw [← insertK_perm,x.property.2 σ]⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  commutes' c := Subtype.ext (by
    change insertK n m (embed 0 m (MvPolynomial.C c)) = embed n m (MvPolynomial.C c)
    rw [insertK_embed,insertR,rename_C])

lemma insertA_eq (a : ↥S) : insertA S = insertBase a := by
  apply hom_ext (erasePoints a) _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  intro p q j
  rw [insertBase_col]
  apply base_inj
  exact insertU_coeff a p q j

lemma insertU_base (a : ↥S) (x : A (bare S)) :
    insertU S (includeBase (bare S) x) = includeBase S (insertBase a x) := by
  rw [← insertA_eq]
  rfl

lemma insert_trace (a : ↥S) (p : R 0 m) (x : U (bare S)) :
    normalizedTrace a (insertR n m p) (insertU S x) =
      insertBase a (normalizedTrace (erasePoints a) p x) := by
  rw [← insertA_eq]
  apply Subtype.ext
  change orbitSum (weight a _ * insertK n m x.val) =
    insertK n m (orbitSum (weight (erasePoints a) p * x.val))
  have he : (index 0 m (erasePoints a).val).val = (index n m a.val).val := erase_box a
  simp only [orbitSum,weight,map_sum,insertK_perm,map_mul,map_div₀,insertK_embed,insertR_delta,he]

end IsoComm.V19.Hilb.Frame

