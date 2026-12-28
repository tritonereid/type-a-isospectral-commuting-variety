import Proof.V19DepthAltPower

/-!
# Simultaneous denominators on intersections of ordered charts

If D is the product of the c defining minors then the chart ring is the
increasing union of J^(cd)/D^d. This avoids any local freeness assumptions
on the chart itself.
-/

noncomputable section
namespace IsoComm.V19.Hilb
variable {n m d : ℕ} {S T : Finset (Fin (count n m))}

def den (n m : ℕ) (S : Finset (Fin (count n m))) : R n m :=
  ∏ i ∈ S, delta n (index n m i).val

lemma den_ne (n m : ℕ) (S : Finset (Fin (count n m))) : den n m S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (index n m i).property

lemma den_mem (n m : ℕ) (S : Finset (Fin (count n m))) :
    den n m S ∈ altIdeal n m ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert i S hi ih =>
    rw [den,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ',← den]
    exact Ideal.mul_mem_mul (delta_mem _ _) ih

lemma div_mem_one {i : Fin (count n m)} (hi : i ∈ S)
    {a : R n m} (ha : a ∈ altIdeal n m) :
    embed n m a / embed n m (delta n (index n m i).val) ∈ ordered n m S := by
  induction ha using Submodule.span_induction with
  | mem _ h => obtain ⟨b,rfl⟩ := h; exact ratio_mem b hi
  | zero => rw [map_zero,zero_div]; exact zero_mem _
  | add _ _ _ _ h k => rw [map_add,add_div]; exact add_mem h k
  | smul r _ _ h =>
    rw [smul_eq_mul,map_mul,mul_div_assoc]
    exact mul_mem (poly_mem _ _) h

lemma div_mem_den (ht : T ⊆ S)
    {a : R n m} (ha : a ∈ altIdeal n m ^ T.card) :
    embed n m a / embed n m (den n m T) ∈ ordered n m S := by
  induction T using Finset.induction_on generalizing a with
  | empty => simp [den]
  | @insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi,pow_succ'] at ha
    rw [den,Finset.prod_insert hi,← den,map_mul]
    refine Submodule.mul_induction_on ha (C:=fun a =>
      embed n m a / (embed n m (delta n (index n m i).val) * embed n m (den n m T))
        ∈ ordered n m S) (fun a ha b hb => ?_) (fun _ _ h k => ?_)
    · rw [map_mul,← div_mul_div_comm]
      exact mul_mem (div_mem_one (ht (Finset.mem_insert_self i T)) ha)
        (ih ((Finset.subset_insert i T).trans ht) hb)
    · rw [map_add,add_div]
      exact add_mem h k

lemma div_mem_pow {a : R n m} (ha : a ∈ altIdeal n m ^ (S.card * d)) :
    embed n m a / embed n m (den n m S) ^ d ∈ ordered n m S := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,pow_add] at ha
    rw [pow_succ]
    refine Submodule.mul_induction_on ha (C:=fun a =>
      embed n m a / (embed n m (den n m S)^d * embed n m (den n m S)) ∈ ordered n m S)
      (fun a ha b hb => ?_) (fun _ _ h k => ?_)
    · rw [map_mul,← div_mul_div_comm]
      exact mul_mem (ih ha) (div_mem_den (Finset.Subset.refl _) hb)
    · rw [map_add,add_div]
      exact add_mem h k

abbrev stage (n m : ℕ) (S : Finset (Fin (count n m))) (d : ℕ) :=
  ↥(altIdeal n m ^ (S.card * d))

def fraction (n m : ℕ) (S : Finset (Fin (count n m))) (d : ℕ) :
    stage n m S d →ₗ[BZ n m] ordered n m S where
  toFun p := ⟨embed n m p.val / embed n m (den n m S)^d,div_mem_pow p.property⟩
  map_add' a b := by
    apply Subtype.ext
    change embed n m (a.val + b.val) / _ = embed n m a.val / _ + embed n m b.val / _
    rw [map_add,add_div]
  map_smul' r a := by
    apply Subtype.ext
    change embed n m (r • a.val) / _ = _
    rw [Algebra.smul_def,map_mul,mul_div_assoc,RingHom.id_apply,
      ← IsScalarTower.algebraMap_smul (R n m) r]
    exact (Algebra.smul_def (algebraMap (BZ n m) (R n m) r)
      (embed n m a.val / embed n m (den n m S)^d)).symm

lemma fraction_inj (n m : ℕ) (S : Finset (Fin (count n m))) (d : ℕ) :
    Function.Injective (fraction n m S d) := by
  intro p q he
  have h := congrArg Subtype.val he
  apply Subtype.ext
  apply embed_inj n m
  exact (div_left_inj₀ (pow_ne_zero d (mt embed_zero.mp (den_ne n m S)))).mp h

def represented (S : Finset (Fin (count n m))) (d : ℕ) (x : K n m) : Prop :=
  ∃ p ∈ altIdeal n m ^ (S.card * d), embed n m p / embed n m (den n m S)^d = x

variable {e : ℕ} {x y : K n m}

lemma represented.range {x : ordered n m S} (h : represented S d x.val) :
    x ∈ LinearMap.range (fraction n m S d) := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨⟨a,ha⟩,Subtype.ext he⟩

lemma represented.mul (h : represented S d x) (g : represented S e y) :
    represented S (d+e) (x*y) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := g
  exact ⟨p*q,by rw [Nat.mul_add,pow_add]; exact Ideal.mul_mem_mul hp hq,
    by rw [map_mul,pow_add,div_mul_div_comm]⟩

lemma represented.mono (h : represented S d x) (hle : d ≤ e) : represented S e x := by
  have hone : represented S (e-d) 1 := by
    refine ⟨den n m S ^ (e-d),?_,?_⟩
    · rw [pow_mul]
      exact Ideal.pow_mem_pow (den_mem n m S) _
    · rw [map_pow,div_self (pow_ne_zero _ (mt embed_zero.mp (den_ne n m S)))]
  simpa only [Nat.add_sub_of_le hle,mul_one] using h.mul hone

lemma represented.add (h : represented S d x) (g : represented S d y) :
    represented S d (x+y) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := g
  exact ⟨p+q,add_mem hp hq,by rw [map_add,add_div]⟩

lemma represented.ratio {i : Fin (count n m)} (hi : i ∈ S) (b : Box m) :
    represented S 1 (ratio b (index n m i)) := by
  refine ⟨den n m (S.erase i) * delta n b,?_,?_⟩
  · rw [Nat.mul_one,← Finset.card_erase_add_one hi,pow_succ]
    exact Ideal.mul_mem_mul (den_mem _ _ _) (delta_mem _ _)
  · have h : den n m S = delta n (index n m i).val * den n m (S.erase i) :=
      (Finset.mul_prod_erase S (fun j => delta n (index n m j).val) hi).symm
    rw [Hilb.ratio,pow_one,h,mul_comm (den n m (S.erase i)),map_mul,map_mul]
    exact mul_div_mul_right _ _ (mt embed_zero.mp (den_ne n m _))

theorem represented_of_mem (h : x ∈ ordered n m S) : ∃ d, represented S d x := by
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,hi,b,rfl⟩ := h
    exact ⟨1,represented.ratio hi b⟩
  | algebraMap p => exact ⟨0,p,by simp [Ideal.one_eq_top],by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨d,hd⟩ := hx
    obtain ⟨e,he⟩ := hy
    exact ⟨max d e,(hd.mono (le_max_left _ _)).add (he.mono (le_max_right _ _))⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨d,hd⟩ := hx
    obtain ⟨e,he⟩ := hy
    exact ⟨d+e,hd.mul he⟩

theorem common_stage {l : ℕ} (z : Fin l → ordered n m S) :
    ∃ d, ∀ i, z i ∈ LinearMap.range (fraction n m S d) := by
  choose d hd using fun i => represented_of_mem (z i).property
  exact ⟨Finset.univ.sup d,fun i =>
    ((hd i).mono (Finset.le_sup (f:=d) (Finset.mem_univ i))).range⟩

theorem flat_of_stages {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (V : ℕ → Type*) [∀ d, AddCommGroup (V d)] [∀ d, Module A (V d)]
    (i : ∀ d, V d →ₗ[A] M) (hinj : ∀ d, Function.Injective (i d))
    (hc : ∀ {l : ℕ} (z : Fin l → M), ∃ d, ∀ k, z k ∈ LinearMap.range (i d))
    (hf : ∀ d, Module.Flat A (V d)) : Module.Flat A M := by
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro l f z h
  obtain ⟨d,hd⟩ := hc z
  choose p hp using hd
  have hF : ∑ k, f k • p k = 0 := by
    apply hinj d
    simp only [map_sum,map_smul,hp,map_zero,h]
  have := hf d
  obtain ⟨k,a,y,he,ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hF
  refine ⟨k,a,fun j => i d (y j),fun t => ?_,ha⟩
  rw [← hp t,he t,map_sum]
  exact Finset.sum_congr rfl (fun j _ => map_smul _ _ _)

theorem flat_ordered_z_all (S : Finset (Fin (count n m))) :
    Module.Flat (BZ n m) (ordered n m S) :=
  flat_of_stages (stage n m S) (fraction n m S) (fraction_inj n m S)
    common_stage (fun d => alt_pow_flat n m (S.card * d))

theorem flat_ordered_z (_hS : S.Nonempty) :
    Module.Flat (BZ n m) (ordered n m S) := flat_ordered_z_all S

end IsoComm.V19.Hilb
