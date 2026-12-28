import Proof.V19Planes
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Projective coordinates for Hilbert schemes of points on the plane

Use the Plücker coordinates indexed by lists of m monomials. Both
exponents can be bounded by m−1 by the characteristic relations. Each
open is affine and its nonempty finite intersections are described by
adjoining ratios of minors. The ordered charts have polynomial base R.
The unordered charts are obtained by taking permutation invariants.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring Matrix Equiv
open scoped Classical

abbrev Box (m : ℕ) := Fin m → Fin m × Fin m

variable {n m : ℕ}

def evalMatrix (n : ℕ) (b : Box m) : Matrix (Fin m) (Fin m) (R n m) :=
  Matrix.of fun k j => px n k ^ (b j).1.val * py n k ^ (b j).2.val

def delta (n : ℕ) (b : Box m) : R n m := (evalMatrix n b).det

theorem delta_perm (n : ℕ) (σ : Orderings m) (b : Box m) :
    qPoly σ (delta n b) = (Perm.sign σ : ℤ) * delta n b := by
  let f := (qPoly (n := n) σ).toRingHom
  have he : f.mapMatrix (evalMatrix n b) = (evalMatrix n b).submatrix σ id := by
    ext k j : 1
    change qPoly σ (evalMatrix n b k j) = _
    simp [evalMatrix]
  change f _ = _
  rw [delta,RingHom.map_det,he,Matrix.det_permute]

def powers (m : ℕ) : Box m := fun j => (j,⟨0,Nat.zero_lt_of_lt j.isLt⟩)

theorem powers_ne (n m : ℕ) : delta n (powers m) ≠ 0 := by
  have he : evalMatrix n (powers m) = vandermonde (px n) := by
    ext k j
    simp [evalMatrix,powers,vandermonde_apply]
  rw [delta,he,det_vandermonde_ne_zero_iff]
  exact px_inj n m

abbrev Basic (n m : ℕ) := {b : Box m // delta n b ≠ 0}

instance (n m : ℕ) : Nonempty (Basic n m) := ⟨⟨powers m,powers_ne n m⟩⟩

def count (n m : ℕ) := Fintype.card (Basic n m)

def index (n m : ℕ) : Fin (count n m) ≃ Basic n m :=
  (Fintype.equivFin (Basic n m)).symm

def ratio (b : Box m) (a : Basic n m) : K n m := embed n m (delta n b) / embed n m (delta n a.1)

theorem ratio_fixed (b : Box m) (a : Basic n m) : fixed (ratio b a) := by
  intro σ
  have hn : ((Perm.sign σ : ℤ) : K n m) ≠ 0 :=
    (IsUnit.map (Int.castRingHom (K n m)) (Perm.sign σ).isUnit).ne_zero
  rw [ratio,map_div₀,perm_embed,perm_embed,delta_perm,delta_perm,map_mul,map_mul,
    map_intCast,mul_div_mul_left _ _ hn]

/-- The ordered affine chart intersection in the blow-up by the alternants. -/
def ordered (n m : ℕ) (S : Finset (Fin (count n m))) : Subalgebra (R n m) (K n m) :=
  Algebra.adjoin (R n m) {x | ∃ i ∈ S, ∃ b, x = ratio b (index n m i)}

variable {S T : Finset (Fin (count n m))}

lemma ordered_mono (h : S ⊆ T) : ordered n m S ≤ ordered n m T :=
  Algebra.adjoin_mono fun _ ⟨i,hi,b,hb⟩ => ⟨i,h hi,b,hb⟩

lemma ratio_mem (b : Box m) {i : Fin (count n m)} (hi : i ∈ S) :
    ratio b (index n m i) ∈ ordered n m S :=
  Algebra.subset_adjoin ⟨i,hi,b,rfl⟩

lemma poly_mem (S : Finset (Fin (count n m))) (f : R n m) :
    embed n m f ∈ ordered n m S := (ordered n m S).algebraMap_mem f

lemma perm_mem {x : K n m} (hx : x ∈ ordered n m S) (σ : Orderings m) :
    perm n σ x ∈ ordered n m S := by
  induction hx using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,hi,b,rfl⟩ := h
    rw [ratio_fixed b _ σ]
    exact ratio_mem b hi
  | algebraMap f => rw [perm_embed]; exact poly_mem _ _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The affine coordinate ring on the corresponding unordered intersection. -/
def base (n m : ℕ) (S : Finset (Fin (count n m))) : Subring (K n m) where
  carrier := {x | x ∈ ordered n m S ∧ fixed x}
  zero_mem' := ⟨zero_mem _,fun _ => map_zero _⟩
  one_mem' := ⟨one_mem _,fun _ => map_one _⟩
  add_mem' := fun x y => ⟨add_mem x.1 y.1,fun σ => by rw [map_add,x.2 σ,y.2 σ]⟩
  mul_mem' := fun x y => ⟨mul_mem x.1 y.1,fun σ => by rw [map_mul,x.2 σ,y.2 σ]⟩
  neg_mem' := fun x => ⟨neg_mem x.1,fun σ => by rw [map_neg,x.2 σ]⟩

theorem orbitSum_mem {x : K n m} (hx : x ∈ ordered n m S) :
    orbitSum x ∈ base n m S :=
  ⟨(ordered n m S).sum_mem fun σ _ => perm_mem hx σ, fixed_sum x⟩

end IsoComm.V19.Hilb
