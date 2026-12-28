import Proof.V19Subst
import Proof.V19DepthPlaneY

/-!
# Independent coordinates on an ordered chart

The extra point variables act as polynomial coordinates over the ring
formed by the ordered points p and ratios of determinants.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring MvPolynomial
open scoped Classical

variable {n m : ℕ} {S : Finset (Fin (count n m))}

def put (i : Fin n) (a b : R n m) : ZEndo n m where
  hom := aeval (fun
    | .inl (.inl j) => if j = i then a else zx m j
    | .inl (.inr j) => if j = i then b else zy m j
    | .inr s => X (.inr s))
  fst _ := aeval_X _ _
  snd _ := aeval_X _ _

abbrev setZ (S : Finset (Fin (count n m))) (i : Fin n) (a b : R n m) : U S →+* U S :=
  (put i a b).act S

def Xe (S : Finset (Fin (count n m))) (i : Fin n) : U S := onChart S (zx m i)
def Ye (S : Finset (Fin (count n m))) (i : Fin n) : U S := onChart S (zy m i)
def xp (S : Finset (Fin (count n m))) (k : Fin m) : U S := onChart S (px n k)
def yp (S : Finset (Fin (count n m))) (k : Fin m) : U S := onChart S (py n k)

def inc (S : Finset (Fin (count n m))) : R n m →+* U S :=
  algebraMap (R n m) (ordered n m S)

theorem inc_eq (p : R n m) : inc S p = onChart S p := rfl

lemma inc_inj (S : Finset (Fin (count n m))) : Function.Injective (inc S) :=
  fun _ _ h => embed_inj n m (congrArg Subtype.val h)

def BaseOnly (x : U S) : Prop := ∀ φ : ZEndo n m, φ.act S x = x

def indep (i : Fin n) (x : U S) : Prop := ∀ a b, setZ S i a b x = x

lemma BaseOnly.indep {x : U S} (h : BaseOnly x) (i : Fin n) : indep i x :=
  fun a b => h (put i a b)

lemma BaseOnly.mul {x y : U S} (hx : BaseOnly x) (hy : BaseOnly y) :
    BaseOnly (x*y) := fun φ => by rw [map_mul,hx φ,hy φ]

lemma base_xp (S : Finset (Fin (count n m))) (k : Fin m) : BaseOnly (xp S k) :=
  fun φ => by rw [xp,ZEndo.act_onChart,φ.fst]

lemma base_yp (S : Finset (Fin (count n m))) (k : Fin m) : BaseOnly (yp S k) :=
  fun φ => by rw [yp,ZEndo.act_onChart,φ.snd]

variable {i j : Fin n} (a b : R n m)

@[simp] theorem setZ_Xe (i : Fin n) : setZ S i a b (Xe S i) = onChart S a := by
  rw [Xe,setZ,ZEndo.act_onChart]
  simp [put,zx]

@[simp] theorem setZ_Ye (i : Fin n) : setZ S i a b (Ye S i) = onChart S b := by
  rw [Ye,setZ,ZEndo.act_onChart]
  simp [put,zy]

lemma indep_Xe (S : Finset (Fin (count n m))) (h : j ≠ i) : indep i (Xe S j) := by
  intro u v
  rw [Xe,setZ,ZEndo.act_onChart]
  simp [put,zx,h]

lemma indep_Ye (S : Finset (Fin (count n m))) (h : j ≠ i) : indep i (Ye S j) := by
  intro u v
  rw [Ye,setZ,ZEndo.act_onChart]
  simp [put,zy,h]

def evalZ (S : Finset (Fin (count n m))) (i : Fin n) (k : Fin m) :=
  setZ S i (px n k) (py n k)

lemma put_graph (i : Fin n) (k : Fin m) : (put i (px n k) (py n k)).hom = graph i k := by
  apply algHom_ext
  rintro ((j|j)|l)
  · by_cases h : j = i <;> simp [put,graph,h,px,zx]
  · by_cases h : j = i <;> simp [put,graph,h,py,zy]
  · simp [put,graph]

lemma evalZ_equiv (i : Fin n) (k : Fin m) (x : U S) :
    vanishes i k x.val ↔ evalZ S i k x = 0 := by
  let φ := put i (px n k) (py n k)
  obtain ⟨q,hq,hq',p,h1,h2⟩ := φ.corr x
  have he : embed n m q * (evalZ S i k x).val = embed n m (graph i k p) := by
    rw [← put_graph]
    exact h2
  have hg : graph i k q = q := by rw [← put_graph]; exact hq φ
  constructor
  · rintro ⟨r,s,hs,ha,hb⟩
    have e : s*p = q*r := by
      apply embed_inj n m
      rw [map_mul,map_mul,← h1,← ha,mul_left_comm]
    have hh := congrArg (graph i k) e
    rw [map_mul,map_mul,hb,mul_zero] at hh
    rw [(mul_eq_zero.mp hh).resolve_left hs,map_zero] at he
    exact Subtype.ext ((mul_eq_zero.mp he).resolve_left (mt embed_zero.mp hq'))
  · intro h
    refine ⟨p,q,by rwa [hg],h1,?_⟩
    rw [h,Subalgebra.coe_zero,mul_zero] at he
    exact embed_zero.mp he.symm

lemma mem_universal (x : U S) (i : Fin n) :
    x ∈ universal S i ↔ ∀ k, evalZ S i k x = 0 :=
  forall_congr' fun k => evalZ_equiv i k x

end IsoComm.V19.Hilb
