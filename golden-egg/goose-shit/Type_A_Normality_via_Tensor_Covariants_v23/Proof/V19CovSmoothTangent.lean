import Proof.V19CovSmoothMatrix

/-!
# The tangent map in normalized cyclic coordinates

A derivation and an infinitesimal change of frame determine a
linearized commuting pair together with the motion of the cyclic vector.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Matrix Module LinearMap
open scoped Classical
variable {k A L : Type*} [Field k] [CommRing A] [Algebra k A]
variable [Field L] [Algebra k L] [Algebra A L] {m n : ℕ}

abbrev Motion (k A L : Type*) [Field k] [CommRing A] [Algebra k A] [Field L]
    [Algebra k L] [Algebra A L] (m : ℕ) := Derivation k A L × Mat L m

abbrev img (L : Type*) [Field L] [Algebra A L] (M : Mat A m) :=
  (algebraMap A L).mapMatrix M

abbrev vec (L : Type*) [Field L] [Algebra A L] (u : Vec A m) := algebraMap A L ∘ u

def deltaM (M : Mat A m) : Motion k A L m →ₗ[L] Mat L m where
  toFun t := M.map t.1 + t.2 * img L M - img L M * t.2
  map_add' t u := by
    have h : M.map (t + u).1 = M.map t.1 + M.map u.1 := by ext; rfl
    rw [h,Prod.snd_add,add_mul,mul_add]
    abel
  map_smul' c t := by
    have h : M.map (c • t).1 = c • M.map t.1 := by ext; rfl
    rw [h,Prod.smul_snd,smul_mul_assoc,mul_smul_comm,RingHom.id_apply,smul_sub,smul_add]

def deltaV (v : Vec A m) : Motion k A L m →ₗ[L] Vec L m where
  toFun t := (t.1 ∘ v) + t.2 *ᵥ vec L v
  map_add' t u := by
    have h : ((t + u).1 ∘ v) = (t.1 ∘ v) + (u.1 ∘ v) := rfl
    rw [h,Prod.snd_add,add_mulVec]
    abel
  map_smul' c t := by
    have h : ((c • t).1 ∘ v) = c • (t.1 ∘ v) := rfl
    rw [h,Prod.smul_snd,smul_mulVec,RingHom.id_apply,smul_add]

variable (t : Motion k A L m)

lemma deltaM_mul (M N : Mat A m) :
    deltaM (M * N) t = deltaM M t * img L N + img L M * deltaM N t := by
  have h : (M * N).map t.1 = M.map t.1 * img L N + img L M * N.map t.1 := by
    ext i j : 1
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,Derivation.leibniz,Algebra.smul_def,
      Matrix.add_apply,img,RingHom.mapMatrix_apply,Finset.sum_add_distrib]
    simp only [mul_comm (t.1 _),add_comm]
  change (M * N).map t.1 + t.2 * img L (M * N) - img L (M * N) * t.2 =
    (M.map t.1 + t.2 * img L M - img L M * t.2) * img L N +
      img L M * (N.map t.1 + t.2 * img L N - img L N * t.2)
  rw [h,show img L (M*N) = img L M * img L N from map_mul _ _ _]
  simp only [sub_mul,mul_sub,add_mul,mul_add,mul_assoc]
  abel

lemma deltaV_mul (M : Mat A m) (v : Vec A m) :
    deltaV (M *ᵥ v) t = deltaM M t *ᵥ vec L v + img L M *ᵥ deltaV v t := by
  have h : (t.1 ∘ (M *ᵥ v)) = M.map t.1 *ᵥ vec L v + img L M *ᵥ (t.1 ∘ v) := by
    funext i
    simp only [Function.comp_apply,mulVec,dotProduct,map_sum,Derivation.leibniz,Algebra.smul_def,
      Pi.add_apply,img,RingHom.mapMatrix_apply,Matrix.map_apply,vec,Finset.sum_add_distrib]
    simp only [mul_comm (t.1 _),add_comm]
  have he : vec L (M *ᵥ v) = img L M *ᵥ vec L v := funext ((algebraMap A L).map_mulVec M v)
  change (t.1 ∘ (M *ᵥ v)) + t.2 *ᵥ vec L (M *ᵥ v) =
    (M.map t.1 + t.2 * img L M - img L M * t.2) *ᵥ vec L v +
      img L M *ᵥ ((t.1 ∘ v) + t.2 *ᵥ vec L v)
  rw [h,he]
  simp only [sub_mulVec,add_mulVec,mulVec_add,mulVec_mulVec]
  abel

lemma deltaV_single (j : Fin m) : deltaV (Pi.single j (1:A)) t = t.2.col j := by
  have h : (t.1 ∘ Pi.single j 1) = 0 := by
    funext l
    by_cases e : l = j <;> simp [e]
  have he : vec L (Pi.single j (1:A)) = Pi.single j 1 := by
    funext l
    by_cases e : l = j <;> simp [e,vec]
  change (t.1 ∘ Pi.single j 1) + t.2 *ᵥ vec L (Pi.single j (1:A)) = _
  rw [h,he,zero_add,mulVec_single_one]


variable {X Y : Mat A m} {c : ℕ → ℕ → Vec A m}

lemma delta_columns (hx : ∀ p q, X *ᵥ c p q = c (p+1) q)
    (hy : ∀ p q, Y *ᵥ c p q = c p (q+1))
    (ex : deltaM X t = 0) (ey : deltaM Y t = 0) (ev : deltaV (c 0 0) t = 0) :
    ∀ p q, deltaV (c p q) t = 0 := by
  intro p q
  induction p with
  | zero =>
    induction q with
    | zero => exact ev
    | succ q ih => rw [← hy,deltaV_mul,ey,ih,zero_mulVec,mulVec_zero,add_zero]
  | succ p ih => rw [← hx,deltaV_mul,ex,ih,zero_mulVec,mulVec_zero,add_zero]

def pair (e : X * Y = Y * X) (v : Vec A m) :
    Motion k A L m →ₗ[L] LinearMap.ker (lin (img L X) (img L Y) (vec L v)) :=
  ((deltaM X).prod ((deltaM Y).prod 0)).codRestrict _ fun t => by
    have h := congrArg (fun M => deltaM M t) e
    rw [deltaM_mul,deltaM_mul] at h
    change deltaM X t * img L Y - img L Y * deltaM X t +
      (img L X * deltaM Y t - deltaM Y t * img L X) + vecMulVec (vec L v) 0 = 0
    rw [vecMulVec_zero,add_zero]
    rw [sub_add_sub_comm,add_comm (img L Y * deltaM X t),h,sub_self]

def spec (z : Vec A n) : Motion k A L m →ₗ[L] Vec L n where
  toFun t := t.1 ∘ z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bound (hx : ∀ p q, X *ᵥ c p q = c (p+1) q)
    (hy : ∀ p q, Y *ᵥ c p q = c p (q+1)) (e : X * Y = Y * X)
    (hc : ∀ j : Fin m, ∃ p q, c p q = Pi.single j 1) (z w : Vec A n)
    (hr : ∀ D : Derivation k A L, (∀ i, D (z i) = 0) → (∀ i, D (w i) = 0) →
      (∀ p q i, D (c p q i) = 0) → D = 0) :
    Module.Finite L (Derivation k A L) ∧ finrank L (Derivation k A L) ≤ 2*(m+n) := by
  let T := (pair (k := k) (L := L) e (c 0 0)).prod
    ((deltaV (c 0 0)).prod ((spec z).prod (spec w)))
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro t ht
    have h₁ := congrArg Subtype.val (congrArg Prod.fst ht)
    have hcol := delta_columns t hx hy (congrArg Prod.fst h₁)
      (congrArg (Prod.fst ∘ Prod.snd) h₁) (congrArg (Prod.fst ∘ Prod.snd) ht)
    have hg : t.2 = 0 := by
      ext i j : 1
      obtain ⟨p,q,h⟩ := hc j
      have h' := hcol p q
      rw [h,deltaV_single] at h'
      exact congrFun h' i
    refine Prod.ext (hr t.1 ?_ ?_ ?_) hg
    · exact congrFun (congrArg (fun u => u.2.2.1) ht)
    · exact congrFun (congrArg (fun u => u.2.2.2) ht)
    · intro p q
      have h : (t.1 ∘ c p q) + t.2 *ᵥ vec L (c p q) = 0 := hcol p q
      rw [hg,zero_mulVec,add_zero] at h
      exact congrFun h
  have hdim : finrank L (LinearMap.ker (lin (img L X) (img L Y) (vec L (c 0 0)))) =
      m*m + m := by
    apply lin_dimension (c := fun p q => vec L (c p q))
    · intro p q
      rw [← hx]
      exact (funext ((algebraMap A L).map_mulVec _ _)).symm
    · intro p q
      rw [← hy]
      exact (funext ((algebraMap A L).map_mulVec _ _)).symm
    · intro j
      obtain ⟨p,q,h⟩ := hc j
      refine ⟨p,q,?_⟩
      rw [h]
      funext l
      by_cases e : l = j <;> simp [e,vec]
  have hm := Module.Finite.of_injective T hinj
  have hd := Module.Finite.of_injective
    (LinearMap.inl L (Derivation k A L) (Mat L m)) LinearMap.inl_injective
  refine ⟨hd,?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Motion,finrank_prod,hdim,Mat,Vec,finrank_pi,finrank_matrix,Fintype.card_fin,
    finrank_self,mul_one] at hle
  omega

end IsoComm.V19.Hilb.Smooth
