import Proof.V19OperatorEquiv

/-!
# Substitution of the auxiliary coordinates on ratio charts

Every denominator in use is a polynomial in the ordered Hilbert
coordinates alone. Hence all polynomial substitutions of z, including
non-injective ones, extend to the chart ring.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring MvPolynomial
open scoped Classical

variable {n m : ℕ} {S : Finset (Fin (count n m))}
abbrev U (S : Finset (Fin (count n m))) := ↥(ordered n m S)

structure ZEndo (n m : ℕ) where
  hom : R n m →ₐ[ℂ] R n m
  fst : ∀ j, hom (px n j) = px n j
  snd : ∀ j, hom (py n j) = py n j

def basePoly (p : R n m) : Prop := ∀ φ : ZEndo n m, φ.hom p = p

theorem base_delta (n : ℕ) (b : Box m) : basePoly (delta n b) := by
  intro φ
  let f := φ.hom.toRingHom
  have he : f.mapMatrix (evalMatrix n b) = evalMatrix n b := by
    ext r s : 1
    change φ.hom (evalMatrix n b r s) = _
    simp [evalMatrix,φ.fst,φ.snd]
  change f _ = _
  rw [delta,RingHom.map_det,he]

lemma basePoly.mul {a b : R n m} (ha : basePoly a) (hb : basePoly b) :
    basePoly (a*b) := fun φ => by rw [map_mul,ha φ,hb φ]

namespace ZEndo
variable (φ : ZEndo n m)

def Corresponds (x y : K n m) : Prop :=
  ∃ q : R n m, basePoly q ∧ q ≠ 0 ∧ ∃ p : R n m,
    embed n m q * x = embed n m p ∧ embed n m q * y = embed n m (φ.hom p)

variable {φ} {x x' y y' : K n m}

lemma Corresponds.unique (h : φ.Corresponds x y) (g : φ.Corresponds x y') : y = y' := by
  obtain ⟨q,bq,hq,p,h,h'⟩ := h
  obtain ⟨s,bs,hs,r,g,g'⟩ := g
  have eq : s*p = q*r := by
    apply embed_inj n m
    rw [map_mul,map_mul,← h,← g,mul_left_comm]
  apply mul_left_cancel₀ (show embed n m s ≠ 0 by rwa [Ne,embed_zero])
  apply mul_left_cancel₀ (show embed n m q ≠ 0 by rwa [Ne,embed_zero])
  rw [mul_left_comm (embed n m q) _ y,h',g',← map_mul,← map_mul]
  have e := congrArg φ.hom eq
  rw [map_mul,map_mul,bq φ,bs φ] at e
  rw [e]

lemma Corresponds.add (h : φ.Corresponds x y) (g : φ.Corresponds x' y') :
    φ.Corresponds (x+x') (y+y') := by
  obtain ⟨q,bq,hq,p,h,h'⟩ := h
  obtain ⟨s,bs,hs,r,g,g'⟩ := g
  refine ⟨q*s,bq.mul bs,mul_ne_zero hq hs,s*p+q*r,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,mul_add,mul_assoc _ _ x',g,
      mul_comm (embed n m q) (embed n m s),mul_assoc,h]
  · rw [map_mul,map_add,map_mul,map_mul,bq φ,bs φ,map_add,map_mul,map_mul,
      mul_add,mul_assoc _ _ y',g',mul_comm (embed n m q) (embed n m s),mul_assoc,h']

lemma Corresponds.mul (h : φ.Corresponds x y) (g : φ.Corresponds x' y') :
    φ.Corresponds (x*x') (y*y') := by
  obtain ⟨q,bq,hq,p,h,h'⟩ := h
  obtain ⟨s,bs,hs,r,g,g'⟩ := g
  exact ⟨q*s,bq.mul bs,mul_ne_zero hq hs,p*r,
    by rw [map_mul,map_mul,mul_mul_mul_comm,h,g],
    by rw [map_mul,map_mul,map_mul,mul_mul_mul_comm,h',g']⟩

variable (φ)
lemma corresponds_poly (p : R n m) : φ.Corresponds (embed n m p) (embed n m (φ.hom p)) :=
  ⟨1,fun _ => map_one _,one_ne_zero,p,by simp,by simp⟩

lemma corresponds_ratio (b : Box m) (a : Basic n m) :
    φ.Corresponds (ratio b a) (ratio b a) := by
  have he : embed n m (delta n a.1) * ratio b a = embed n m (delta n b) := by
    rw [ratio,mul_div_cancel₀ _ (show embed n m (delta n a.1) ≠ 0 from
      mt embed_zero.mp a.property)]
  exact ⟨_,base_delta _ _,a.property,_,he,by rwa [base_delta _ _ φ]⟩

lemma exists_ext (x : K n m) (hx : x ∈ ordered n m S) :
    ∃ y ∈ ordered n m S, φ.Corresponds x y := by
  induction hx using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,hi,b,rfl⟩ := h
    exact ⟨_,ratio_mem _ hi,φ.corresponds_ratio _ _⟩
  | algebraMap p => exact ⟨_,poly_mem _ _,φ.corresponds_poly p⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨_,hx,h⟩ := hx
    obtain ⟨_,hy,g⟩ := hy
    exact ⟨_,add_mem hx hy,h.add g⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨_,hx,h⟩ := hx
    obtain ⟨_,hy,g⟩ := hy
    exact ⟨_,mul_mem hx hy,h.mul g⟩

def image (x : U S) : U S :=
  ⟨(φ.exists_ext x x.property).choose,(φ.exists_ext x x.property).choose_spec.1⟩

lemma corr (x : U S) : φ.Corresponds x.val (φ.image x).val :=
  (φ.exists_ext x x.property).choose_spec.2

def act (S : Finset (Fin (count n m))) : U S →+* U S where
  toFun := φ.image
  map_zero' := Subtype.ext ((φ.corr 0).unique (by
    simpa using φ.corresponds_poly 0))
  map_one' := Subtype.ext ((φ.corr 1).unique (by
    simpa using φ.corresponds_poly 1))
  map_add' x y := Subtype.ext ((φ.corr _).unique ((φ.corr x).add (φ.corr y)))
  map_mul' x y := Subtype.ext ((φ.corr _).unique ((φ.corr x).mul (φ.corr y)))

@[simp] lemma act_onChart (S : Finset (Fin (count n m))) (p : R n m) :
    φ.act S (onChart S p) = onChart S (φ.hom p) :=
  Subtype.ext ((φ.corr _).unique (φ.corresponds_poly p))

end ZEndo
end IsoComm.V19.Hilb
