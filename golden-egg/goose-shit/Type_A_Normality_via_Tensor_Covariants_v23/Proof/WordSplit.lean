import Proof.WordReflection

/-!
# Decomposition of an invariant word family

A leading orbit without a first-pair pivot is lifted by its smaller
member, which contains the first x variable. A pivoting orbit is lifted
after division by the first y difference. Averaging each lift gives a
strictly smaller invariant remainder.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Word
variable {n r D : ℕ} {m : Word (n+2) r D} {F G : Family (n+2) r D}

def Split (F : Family (n+2) r D) : Prop :=
  ∃ A L : Family (n+2) r D, A ∈ space (n+2) r D ∧ First A ∧ L ∈ space (n+2) r D ∧
    F = A + refl A + dy n • L

theorem Split.zero (n r D : ℕ) : Split (0 : Family (n+2) r D) := by
  refine ⟨0,0,Submodule.zero_mem _,fun _ _ => rfl,Submodule.zero_mem _,?_⟩
  funext q; simp [refl]

theorem Split.add (hf : Split F) (hg : Split G) : Split (F + G) := by
  obtain ⟨A,L,ha,ha',hl,rfl⟩ := hf
  obtain ⟨B,K,hb,hb',hk,rfl⟩ := hg
  refine ⟨A+B,L+K,Submodule.add_mem _ ha hb,?_,Submodule.add_mem _ hl hk,?_⟩
  · intro q h
    rw [Pi.add_apply,ha' q h,hb' q h,add_zero]
  rw [refl_add,smul_add]
  abel

theorem Fixed.nonpivot_lift (hs : Fixed F) (hf : F ∈ space (n+2) r D)
    (hb : Bounded F m) (hsmall : m ≤ m.sw) (hp : ¬m.Pivot 0 1) :
    ∃ R : Family (n+2) r D, R ∈ space (n+2) r D ∧ Split R ∧ Fixed R ∧
      ∀ q, m.orbit ≤ q.orbit → R q = F q := by
  have hm := not_pivot_first_pos hp hsmall
  have he : m ≠ m.sw := by
    intro he
    apply hp
    rw [pivot_first]
    left
    exact ⟨by simpa using congrFun (congrArg Word.x he) 0,
      by simpa using (congrFun (congrArg Word.c he) 0).symm.le⟩
  obtain ⟨A,ha,heq,hlt,ha',h₀⟩ := triangular_restricted m (F m) (hb.all_dvd hf hp)
  refine ⟨A + refl A, Submodule.add_mem _ ha (refl_mem ha),?_,?_,?_⟩
  · exact ⟨A,0,ha,h₀ hm,Submodule.zero_mem _,by simp⟩
  · simp [Fixed,add_comm]
  intro q hq
  rcases hq.eq_or_lt with h|h
  · have he' := hlt m.sw (lt_of_le_of_ne hsmall he)
    rcases orbit_eq_iff.mp h.symm with rfl|rfl
    · simp [refl,he',heq]
    simp [refl,he',heq,hs.at_sw]
  rw [Pi.add_apply,hb q h,ha' q h,ha'.refl q h,add_zero]

def half (n : ℕ) : CRT.Ring (n+2) := C ((2:ℂ)⁻¹)

theorem half_add (a : CRT.Ring (n+2)) : half n * a + half n * a = a := by
  rw [← add_mul,half,←map_add,show (2:ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,map_one,one_mul]

theorem Fixed.pivot_split (hs : Fixed F) (hf : F ∈ space (n+2) r D)
    (hb : Bounded F m) (hp : m.Pivot 0 1) :
    ∃ R : Family (n+2) r D, R ∈ space (n+2) r D ∧ Split R ∧ Fixed R ∧
      ∀ q, m.orbit ≤ q.orbit → R q = F q := by
  obtain ⟨G,hg,hG⟩ := hs.pivot_lift hf hb hp
  let U := half n • (dy n • G)
  have hu : U ∈ space (n+2) r D := Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hg)
  refine ⟨U + refl U,Submodule.add_mem _ hu (refl_mem hu),?_,?_,?_⟩
  · have hhalf : sy n (half n) = half n := rename_C _ _
    refine ⟨0,half n • (G - refl G),Submodule.zero_mem _,fun _ _ => rfl,
      Submodule.smul_mem _ _ (Submodule.sub_mem _ hg (refl_mem hg)),?_⟩
    have hz : refl (0 : Family (n+2) r D) = 0 := by funext q; simp [refl]
    rw [hz,zero_add,zero_add,show U = _ from rfl,refl_smul,refl_smul,hhalf,sy_dy,
      neg_smul,smul_neg,←sub_eq_add_neg,←smul_sub,←smul_sub,smul_comm]
  · simp [Fixed,add_comm]
  intro q hq
  have hq' : m.orbit ≤ q.sw.orbit := by simpa using hq
  have hU (p : Word (n+2) r D) (h : m.orbit ≤ p.orbit) : U p = half n * F p := by
    change half n * (dy n • G) p = _
    rw [hG p h]
  have hhalf : sy n (half n) = half n := rename_C _ _
  rw [Pi.add_apply,hU q hq,refl,hU q.sw hq',map_mul,hhalf,hs.at_sw,sy_sy,half_add]


theorem Fixed.reduce (hs : Fixed F) (hf : F ∈ space (n+2) r D) (hb : Bounded F m) :
    ∃ R : Family (n+2) r D, R ∈ space (n+2) r D ∧ Split R ∧ Fixed R ∧
      ∀ q, m.orbit ≤ q.orbit → R q = F q := by
  have aux (p : Word (n+2) r D) (h : Bounded F p) (hsmall : p ≤ p.sw) :
      ∃ R : Family (n+2) r D, R ∈ space (n+2) r D ∧ Split R ∧ Fixed R ∧
        ∀ q, p.orbit ≤ q.orbit → R q = F q := by
    by_cases hp : p.Pivot 0 1
    · exact hs.pivot_split hf h hp
    exact hs.nonpivot_lift hf h hsmall hp
  rcases le_total m m.sw with h|h
  · exact aux m hb h
  simpa using aux m.sw hb.sw (by simpa using h)

theorem max_orbit (h : F ≠ 0) :
    ∃ m, F m ≠ 0 ∧ Bounded F m := by
  classical
  let T := Finset.univ.filter (fun q => F q ≠ 0)
  have ht : T.Nonempty := by
    obtain ⟨m,hm⟩ := Function.ne_iff.mp h
    exact ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
  obtain ⟨m,hm,h'⟩ := T.exists_max_image orbit ht
  refine ⟨m,(Finset.mem_filter.mp hm).2,fun q hq => ?_⟩
  by_contra hq'
  exact hq.not_ge (h' q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq'⟩))

theorem Fixed.split (hs : Fixed F) (hf : F ∈ space (n+2) r D) : Split F := by
  classical
  let _ : WellFoundedLT (Word (n+2) r D) := Finite.to_wellFoundedLT
  have aux (b : Word (n+2) r D) (G : Family (n+2) r D) (hg : G ∈ space (n+2) r D)
      (hsg : Fixed G) (m) (hb : Bounded G m) (he : m.orbit = b) : Split G := by
    induction b using WellFoundedLT.induction generalizing G m with
    | ind b ih =>
      obtain ⟨R,hr,hr',hsr,he'⟩ := hsg.reduce hg hb
      have h : Split (G - R) := by
        by_cases hz : G - R = 0
        · rw [hz]; exact Split.zero _ _ _
        obtain ⟨q,hq,hb'⟩ := max_orbit hz
        have hl : q.orbit < b := by
          rw [←he]
          exact lt_of_not_ge (fun h => hq (sub_eq_zero.mpr (he' q h).symm))
        refine ih _ hl (G-R) (Submodule.sub_mem _ hg hr) ?_ q hb' rfl
        rw [Fixed,refl_sub,hsg,hsr]
      simpa using h.add hr'
  by_cases hz : F = 0
  · rw [hz]; exact Split.zero _ _ _
  obtain ⟨m,_,hb⟩ := max_orbit hz
  exact aux _ F hf hs m hb rfl

end IsoComm.Chart.Word

