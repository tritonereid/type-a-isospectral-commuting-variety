import Proof.V19CovStrictChart

/-!
# Base change of interpolation operators

The evaluation map can lose rank after specialization. We certify the
annihilating relation before specialization, while the left eigenvectors
survive because they all pair to one with the cyclic vector.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Matrix Module LinearMap Interpolation
open scoped Classical
variable {m : ℕ} {A k L : Type*} [CommRing A] [Field k] [Field L] [Algebra k L]
variable (f : A →+* L) {M H : Matrix (Fin m) (Fin m) A} {x : Fin m → A} {t : Fin m → k}

def act (M : Matrix (Fin m) (Fin m) A) : End L (Fin m → L) :=
  (f.mapMatrix M).mulVecLin

lemma act_apply (M : Matrix (Fin m) (Fin m) A) (z : Fin m → A) :
    act f M (f ∘ z) = f ∘ (M *ᵥ z) :=
  funext (fun i => (f.map_mulVec M z i).symm)

lemma pre_single (i : Fin m) :
    f ∘ (Pi.single i 1 : Fin m → A) = Pi.single i 1 := by
  funext j
  by_cases he : j = i
  · subst j;simp
  · simp [Pi.single_eq_of_ne he]

lemma ext_lift {U : Type*} [AddCommGroup U] [Module L U]
    {X Y : (Fin m → L) →ₗ[L] U} (h : ∀ z, X (f ∘ z) = Y (f ∘ z)) : X = Y := by
  apply (Pi.basisFun L (Fin m)).ext
  intro i
  rw [Pi.basisFun_apply,← pre_single f,h]

def Evaluates (H M : Matrix (Fin m) (Fin m) A) (x : Fin m → A) : Prop :=
  ∀ z i, (H *ᵥ M *ᵥ z) i = x i * (H *ᵥ z) i

lemma act_annih (he : Evaluates H M x) (ht : ∀ i, algebraMap k L (t i) = f (x i))
    (is : List (Fin m)) (z : Fin m → A) :
    ∃ w, annih (act f M) (is.map t) (f ∘ z) = f ∘ w ∧
      ∀ i, (H *ᵥ w) i = ((is.map (fun j => x i - x j)).prod) * (H *ᵥ z) i := by
  induction is generalizing z with
  | nil => exact ⟨z,rfl,fun i => by simp⟩
  | cons j is ih =>
    let y := M *ᵥ z - x j • z
    obtain ⟨w,hw,h⟩ := ih y
    refine ⟨w,?_,fun i => ?_⟩
    · have hs : shift (act f M) (algebraMap k L (t j)) (f ∘ z) = f ∘ y := by
        rw [shift_apply,act_apply,ht]
        funext i
        simp [y]
      rw [List.map_cons,annih_cons,mul_apply_eq_comp,hs,hw]
    · rw [h,List.map_cons,List.prod_cons]
      unfold y
      rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,he,smul_eq_mul]
      ring

lemma act_split (he : Evaluates H M x) (ht : ∀ i, algebraMap k L (t i) = f (x i))
    (hinj : Function.Injective H.mulVec) : annih (act f M) (List.ofFn t) = 0 := by
  apply ext_lift f
  intro z
  obtain ⟨w,hw,h⟩ := act_annih f he ht (List.ofFn _root_.id) z
  have hz : w = 0 := by
    apply hinj
    rw [mulVec_zero]
    funext i
    have hm : i ∈ List.ofFn (_root_.id : Fin m → Fin m) := List.mem_ofFn.mpr ⟨i,rfl⟩
    rw [h,List.prod_eq_zero (List.mem_map.mpr ⟨i,hm,sub_self _⟩),zero_mul,Pi.zero_apply]
  rw [hz] at hw
  funext i
  simpa [List.map_ofFn,Function.comp_def] using congrFun hw i

lemma act_commute {M' : Matrix (Fin m) (Fin m) A} {x' : Fin m → A}
    (he : Evaluates H M x) (he' : Evaluates H M' x')
    (hinj : Function.Injective H.mulVec) :
    ∀ z, act f M (act f M' z) = act f M' (act f M z) := by
  have h : act f M * act f M' = act f M' * act f M := by
    apply ext_lift f
    intro z
    rw [mul_apply_eq_comp,mul_apply_eq_comp,act_apply,act_apply,act_apply,act_apply]
    congr 1
    apply hinj
    funext i
    rw [he,he',he',he,mul_left_comm]
  exact fun z => LinearMap.congr_fun h z

lemma act_eigen (he : Evaluates H M x) (ht : ∀ i, algebraMap k L (t i) = f (x i))
    {w : Fin m → A} (hw : ∀ i, (H *ᵥ w) i = 1) :
    ∀ a ∈ List.ofFn t, Nontrivial (eig (act f M) a) := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  have h : (act f H) * act f M =
      (Matrix.diagonal (f ∘ x)).mulVecLin * act f H := by
    apply ext_lift f
    intro z
    rw [mul_apply_eq_comp,mul_apply_eq_comp,act_apply,act_apply,act_apply]
    funext j
    rw [Function.comp_apply,he,map_mul,mulVecLin_apply,mulVec_diagonal]
    rfl
  have hn : ¬ Function.Surjective (N (act f M) (t i)) := by
    intro hs
    obtain ⟨z,hz⟩ := hs (f ∘ w)
    have ht' : act f H (f ∘ w) i = 1 := by rw [act_apply,Function.comp_apply,hw,map_one]
    have h' := congrFun (LinearMap.congr_fun h z) i
    rw [mul_apply_eq_comp,mul_apply_eq_comp,mulVecLin_apply,mulVec_diagonal,Function.comp_apply] at h'
    rw [← hz,N,shift_apply,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ht,
      h',sub_self] at ht'
    exact zero_ne_one ht'
  have hk : (N (act f M) (t i)).ker ≠ ⊥ :=
    fun e => hn (LinearMap.injective_iff_surjective.mp (ker_eq_bot.mp e))
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨⟨z,eig_iff.mpr hz⟩,0,fun e => hne (congrArg Subtype.val e)⟩

end IsoComm.V19.Hilb.Strict
