import Proof.V19Charts

/-!
# Universal incidence on the ordered charts

The generic fiber of the universal family is the union of the m graphs.
The evaluation matrices are invertible there. All chart denominators
are independent of the extra plane points.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring MvPolynomial Matrix
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

/-- Replace the extra plane point zᵢ by pₖ. -/
def graph (i : Fin n) (k : Fin m) : R n m →ₐ[ℂ] R n m :=
  rename (fun
    | .inl (.inl j) => if j = i then .inr (.inl k) else .inl (.inl j)
    | .inl (.inr j) => if j = i then .inr (.inr k) else .inl (.inr j)
    | .inr s => .inr s)

@[simp] lemma graph_zx (i : Fin n) (k : Fin m) : graph i k (zx m i) = px n k := by
  simp [graph,zx,px]

@[simp] lemma graph_zy (i : Fin n) (k : Fin m) : graph i k (zy m i) = py n k := by
  simp [graph,zy,py]

@[simp] lemma graph_px (i : Fin n) (k j : Fin m) : graph i k (px n j) = px n j :=
  rename_X _ _

@[simp] lemma graph_py (i : Fin n) (k j : Fin m) : graph i k (py n j) = py n j :=
  rename_X _ _

@[simp] theorem graph_delta (i : Fin n) (k : Fin m) (b : Box m) :
    graph i k (delta n b) = delta n b := by
  let f := (graph i k).toRingHom
  have he : f.mapMatrix (evalMatrix n b) = evalMatrix n b := by
    ext r s : 1
    change graph i k (evalMatrix n b r s) = _
    simp [evalMatrix]
  change f _ = _
  rw [delta,RingHom.map_det,he]

def regular (i : Fin n) (k : Fin m) (x : K n m) : Prop :=
  ∃ p q : R n m, graph i k q ≠ 0 ∧ embed n m q * x = embed n m p

def vanishes (i : Fin n) (k : Fin m) (x : K n m) : Prop :=
  ∃ p q : R n m, graph i k q ≠ 0 ∧ embed n m q * x = embed n m p ∧ graph i k p = 0

variable {i : Fin n} {k : Fin m} {x y : K n m}

lemma vanishes_poly (i : Fin n) (k : Fin m) (p : R n m) :
    vanishes i k (embed n m p) ↔ graph i k p = 0 := by
  constructor
  · rintro ⟨r,q,hq,he,hr⟩
    rw [← map_mul,(embed_inj n m).eq_iff] at he
    rw [← he,map_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_left hq
  · exact fun h => ⟨p,1,by simp,by simp,h⟩

lemma regular.mul (hx : regular i k x) (hy : regular i k y) : regular i k (x*y) := by
  obtain ⟨p,q,hq,he⟩ := hx
  obtain ⟨r,s,hs,hf⟩ := hy
  exact ⟨p*r,q*s, by rw [map_mul]; exact mul_ne_zero hq hs,
    by rw [map_mul,map_mul,mul_mul_mul_comm,he,hf]⟩

lemma regular.add (hx : regular i k x) (hy : regular i k y) : regular i k (x+y) := by
  obtain ⟨p,q,hq,he⟩ := hx
  obtain ⟨r,s,hs,hf⟩ := hy
  refine ⟨s*p+q*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_⟩
  rw [map_mul,map_add,map_mul,map_mul,mul_add, mul_assoc _ _ y,hf,
    mul_comm (embed n m q) (embed n m s),mul_assoc,he]

lemma ordered_regular (i : Fin n) (k : Fin m) (hx : x ∈ ordered n m S) :
    regular i k x := by
  induction hx using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨j,_,b,rfl⟩ := h
    have hn := (index n m j).2
    refine ⟨delta n b,delta n (index n m j).1,by rwa [graph_delta],?_⟩
    rw [ratio,mul_div_cancel₀ _ (show embed n m (delta n (index n m j).1) ≠ 0 by
      rwa [Ne,embed_zero])]
  | algebraMap f => exact ⟨f,1,by simp,by rw [map_one,one_mul]⟩
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy

lemma vanishes.add (hx : vanishes i k x) (hy : vanishes i k y) : vanishes i k (x+y) := by
  obtain ⟨p,q,hq,he,hp⟩ := hx
  obtain ⟨r,s,hs,hf,hr⟩ := hy
  refine ⟨s*p+q*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_,by simp [hp,hr]⟩
  rw [map_mul,map_add,map_mul,map_mul,mul_add,mul_assoc _ _ y,hf,
    mul_comm (embed n m q) (embed n m s),mul_assoc,he]

lemma vanishes.mul (hx : vanishes i k x) (hy : regular i k y) : vanishes i k (y*x) := by
  obtain ⟨p,q,hq,he,hp⟩ := hx
  obtain ⟨r,s,hs,hf⟩ := hy
  exact ⟨r*p,s*q,by rw [map_mul]; exact mul_ne_zero hs hq,
    by rw [map_mul,map_mul,mul_mul_mul_comm,hf,he],by simp [hp]⟩

/-- Pullback of the i-th universal ideal. -/
def universal (S : Finset (Fin (count n m))) (i : Fin n) : Ideal (ordered n m S) where
  carrier := {x | ∀ k, vanishes i k x.val}
  zero_mem' := fun k => ⟨0,1,by simp,by simp,by simp⟩
  add_mem' := fun hx hy k => (hx k).add (hy k)
  smul_mem' := fun y _ hx k => (hx k).mul (ordered_regular i k y.property)

theorem universal_poly (S : Finset (Fin (count n m))) (i : Fin n) (f : R n m) :
    (⟨embed n m f,poly_mem S f⟩ : ordered n m S) ∈ universal S i ↔
      ∀ k, graph i k f = 0 :=
  forall_congr' fun k => vanishes_poly i k f

end IsoComm.V19.Hilb
