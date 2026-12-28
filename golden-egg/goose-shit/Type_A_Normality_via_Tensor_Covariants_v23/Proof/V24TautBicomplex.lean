import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso

/-!
# The first-quadrant slice model

This is the slice model of V19CxGridClass through V19CxGridFlip in
its own namespace. The pushforward computation imports a different
model of the total complex with overlapping names. Keeping the slice
model local lets the partial-column argument use both constructions.
-/

/-! A criterion for a cochain map of modules to be a quasi-isomorphism. -/

noncomputable section

namespace IsoComm.V23.Taut.Bicomplex

open CategoryTheory HomologicalComplex

variable {R : Type} [CommRing R] {n i j : ℕ}

abbrev Cplx (R : Type) [CommRing R] := CochainComplex (ModuleCat.{0} R) ℕ

variable {K L : Cplx R} (f : K ⟶ L)

lemma prev (n : ℕ) : (ComplexShape.up ℕ).prev n = n-1 := by cases n <;> simp

lemma equal_classes (K : Cplx R) (n : ℕ) (x y : K.cycles n) :
    K.homologyπ n x = K.homologyπ n y ↔
      ∃ z : K.X (n-1), K.d (n-1) n z = K.iCycles n x - K.iCycles n y := by
  rw [← prev]
  have h : Function.Injective (K.homologyι n) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have e (z : K.cycles n) : K.homologyι n (K.homologyπ n z) =
      K.pOpcycles n (K.iCycles n z) :=
    ConcreteCategory.congr_hom (K.homology_π_ι n) z
  rw [← h.eq_iff,e,e]
  exact (K.sc n).moduleCat_pOpcycles_eq_iff _ _

lemma represented (K : Cplx R) (n : ℕ) (x : K.X n) (hx : K.d n (n+1) x = 0) :
    ∃ y : K.cycles n, K.iCycles n y = x := by
  have e : K.d n ((ComplexShape.up ℕ).next n) x = 0 := by rw [CochainComplex.next]; exact hx
  exact ⟨(K.sc n).cyclesMk x e,(K.sc n).i_cyclesMk x e⟩

lemma on_class (n : ℕ) (x : K.cycles n) :
    homologyMap f n (K.homologyπ n x) = L.homologyπ n (cyclesMap f n x) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f n) x

lemma on_cycle (n : ℕ) (x : K.cycles n) :
    L.iCycles n (cyclesMap f n x) = f.f n (K.iCycles n x) :=
  ConcreteCategory.congr_hom (cyclesMap_i f n) x

lemma comm_d (i j : ℕ) (x : K.X i) :
    L.d i j (f.f i x) = f.f j (K.d i j x) :=
  ConcreteCategory.congr_hom (f.comm i j) x

def Descent : Prop :=
  ∀ (n : ℕ) (x : L.X n) (u : K.X (n+1)), L.d n (n+1) x = f.f (n+1) u →
    ∃ (y : K.X n) (z : L.X (n-1)), L.d (n-1) n z = x - f.f n y

lemma injective (hf : ∀ n, Function.Injective (f.f n)) (h : Descent f)
    (n : ℕ) : Function.Injective (homologyMap f n) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance x
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
  rw [on_class,on_class,equal_classes,on_cycle,on_cycle,← map_sub] at e
  obtain ⟨z,hz⟩ := e
  apply (equal_classes _ _ _ _).mpr
  cases n with
  | zero =>
    refine ⟨0, hf 0 ?_⟩
    rw [map_zero,map_zero,← hz,L.shape _ _ (by simp)]
    rfl
  | succ n =>
    obtain ⟨w,t,ht⟩ := h n z _ hz
    have hd := ConcreteCategory.congr_hom (L.d_comp_d (n-1) n (n+1)) t
    change L.d n (n+1) (L.d (n-1) n t) = 0 at hd
    rw [ht,map_sub,sub_eq_zero,comm_d] at hd
    exact ⟨w,hf _ (hd.symm.trans hz)⟩

lemma surjective (hf : ∀ n, Function.Injective (f.f n)) (h : Descent f)
    (n : ℕ) : Function.Surjective (homologyMap f n) := by
  intro x
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance x
  have hx : L.d n (n+1) (L.iCycles n x) = 0 :=
    ConcreteCategory.congr_hom (L.iCycles_d _ _) x
  obtain ⟨y,z,hz⟩ := h n (L.iCycles n x) 0 (hx.trans (map_zero _).symm)
  have hy : K.d n (n+1) y = 0 := by
    apply hf
    have hd : L.d n (n+1) (L.d (n-1) n z) = 0 :=
      ConcreteCategory.congr_hom (L.d_comp_d _ _ _) z
    rw [hz,map_sub,sub_eq_zero,comm_d,hx] at hd
    exact hd.symm.trans (map_zero _).symm
  obtain ⟨v,hv⟩ := represented K _ _ hy
  refine ⟨K.homologyπ n v,?_⟩
  rw [on_class,eq_comm,equal_classes,on_cycle,hv]
  exact ⟨z,hz⟩

theorem quasi (hf : ∀ n, Function.Injective (f.f n)) (h : Descent f) : QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap,ConcreteCategory.isIso_iff_bijective]
  exact ⟨injective f hf h n,surjective f hf h n⟩

end IsoComm.V23.Taut.Bicomplex


/-! The total cochain complex of a first-quadrant double complex. -/

noncomputable section

namespace IsoComm.V23.Taut.Bicomplex

open CategoryTheory HomologicalComplex

variable {R : Type} [CommRing R] {n i j : ℕ}

/-- The sign is already included in one differential. -/
structure Table (R : Type) [CommRing R] where
  obj : ℕ → ℕ → ModuleCat.{0} R
  h : ∀ i j, obj i j →ₗ[R] obj (i+1) j
  v : ∀ i j, obj i j →ₗ[R] obj i (j+1)
  hh : ∀ i j x, h (i+1) j (h i j x) = 0
  vv : ∀ i j x, v i (j+1) (v i j x) = 0
  hv : ∀ i j x, h i (j+1) (v i j x) + v (i+1) j (h i j x) = 0

namespace Table

variable (T : Table R)

abbrev Raw := ∀ i j, T.obj i j

def slice (n : ℕ) : Submodule R T.Raw where
  carrier := {x | ∀ i j, i+j ≠ n → x i j = 0}
  add_mem' hx hy i j e := by rw [Pi.add_apply,Pi.add_apply,hx _ _ e,hy _ _ e,add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' a _ hx i j e := by rw [Pi.smul_apply,Pi.smul_apply,hx _ _ e,smul_zero]

def coord (i j : ℕ) : T.Raw →ₗ[R] T.obj i j where
  toFun x := x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def H : T.Raw →ₗ[R] T.Raw :=
  LinearMap.pi fun i => LinearMap.pi fun j => by
    cases i with
    | zero => exact 0
    | succ i => exact (T.h i j).comp (T.coord i j)

def V : T.Raw →ₗ[R] T.Raw :=
  LinearMap.pi fun i => LinearMap.pi fun j => by
    cases j with
    | zero => exact 0
    | succ j => exact (T.v i j).comp (T.coord i j)

def δ : T.Raw →ₗ[R] T.Raw := T.H + T.V

lemma δ_apply (x : T.Raw) (i j : ℕ) : T.δ x i j = T.H x i j + T.V x i j := rfl

@[simp] lemma H_zero (x : T.Raw) (j : ℕ) : T.H x 0 j = 0 := rfl
@[simp] lemma V_zero (x : T.Raw) (i : ℕ) : T.V x i 0 = 0 := rfl

@[simp] lemma H_succ (x : T.Raw) (i j : ℕ) :
    T.H x (i+1) j = T.h i j (x i j) := rfl
@[simp] lemma V_succ (x : T.Raw) (i j : ℕ) :
    T.V x i (j+1) = T.v i j (x i j) := rfl

lemma δ_δ (x : T.Raw) : T.δ (T.δ x) = 0 := by
  funext i j
  have hh : T.H (T.H x) i j = 0 := by
    cases i with
    | zero => rfl
    | succ i => cases i <;> simp [T.hh]
  have vv : T.V (T.V x) i j = 0 := by
    cases j with
    | zero => rfl
    | succ j => cases j <;> simp [T.vv]
  simp only [δ,LinearMap.add_apply,map_add,Pi.add_apply,hh,vv,zero_add,add_zero,Pi.zero_apply]
  cases i <;> cases j <;> simp
  exact (add_comm _ _).trans (T.hv _ _ _)

lemma δ_mem (x : T.Raw) (hx : x ∈ T.slice n) : T.δ x ∈ T.slice (n+1) := by
  intro i j e
  rw [δ_apply]
  have hh : T.H x i j = 0 := by
    cases i with
    | zero => rfl
    | succ i => rw [H_succ,hx i j (by omega),map_zero]
  rw [hh,zero_add]
  cases j with
  | zero => rfl
  | succ j => rw [V_succ,hx i j (by omega),map_zero]

def diff (n : ℕ) : T.slice n →ₗ[R] T.slice (n+1) :=
  (T.δ.comp (T.slice n).subtype).codRestrict _ fun x => T.δ_mem _ x.property

lemma diff_diff (n : ℕ) (x : T.slice n) : T.diff _ (T.diff n x) = 0 :=
  Subtype.ext (T.δ_δ x.val)

def total : Cplx R := CochainComplex.of
  (fun n => ModuleCat.of R (T.slice n)) (fun n => ModuleCat.ofHom (T.diff n))
  (fun n => ModuleCat.hom_ext (LinearMap.ext (T.diff_diff n)))

lemma total_d (n : ℕ) : T.total.d n (n+1) = ModuleCat.ofHom (T.diff n) :=
  by
    dsimp only [total,CochainComplex.of]
    rw [CochainComplex.of_d]

end Table

end IsoComm.V23.Taut.Bicomplex


/-! Homogeneous generators of a total complex. -/

noncomputable section

namespace IsoComm.V23.Taut.Bicomplex

open CategoryTheory HomologicalComplex

variable {R : Type} [CommRing R] {n i j : ℕ}

namespace Table

variable (T : Table R)

def atom (i j : ℕ) : T.obj i j →ₗ[R] T.Raw :=
  (LinearMap.single R (fun a => ∀ b, T.obj a b) i).comp
    (LinearMap.single R (fun b => (T.obj i b : Type)) j)

lemma atom_self (x : T.obj i j) : T.atom i j x i j = x := by
  simp [atom]

lemma atom_ne {a b : ℕ} (x : T.obj i j) (h : a ≠ i ∨ b ≠ j) :
    T.atom i j x a b = 0 := by
  by_cases e : a = i
  · subst a
    simp [atom,Pi.single_eq_of_ne (h.resolve_left (not_not.mpr rfl))]
  simp [atom,Pi.single_eq_of_ne e]

lemma atom_mem (x : T.obj i j) : T.atom i j x ∈ T.slice (i+j) :=
  fun a b e => T.atom_ne x (by omega)

lemma atom_unique {x : T.Raw} (hx : x ∈ T.slice n) {y : T.obj n 0}
    (h : ∀ a b, x a (b+1) = 0) (e : x n 0 = y) : x = T.atom n 0 y := by
  funext a b
  cases b with
  | zero =>
    by_cases ha : a = n
    · subst a
      rw [e,atom_self]
    rw [hx a 0 (by omega),atom_ne _ _ (Or.inl ha)]
  | succ b => rw [h,atom_ne _ _ (Or.inr (Nat.succ_ne_zero _))]

lemma atom_row (x : T.obj i j) (a b : ℕ) (e : j < b) :
    T.H (T.atom i j x) a b = 0 := by
  cases a with
  | zero => rfl
  | succ a => rw [H_succ,atom_ne _ _ (Or.inr e.ne'),map_zero]

lemma atom_δ_top (x : T.obj i j) :
    T.δ (T.atom i j x) i (j+1) = T.v i j x := by
  rw [δ_apply,atom_row _ _ _ _ (Nat.lt_succ_self _),V_succ,atom_self,zero_add]

lemma atom_δ_above (x : T.obj i j) (a b : ℕ) (e : j+1 < b) :
    T.δ (T.atom i j x) a b = 0 := by
  cases b with
  | zero => omega
  | succ b =>
    rw [δ_apply,atom_row _ _ _ _ (by omega),V_succ,
      atom_ne _ _ (Or.inr (by omega)),map_zero,add_zero]

lemma atom_closed (x : T.obj i 0) (h : T.v i 0 x = 0) :
    T.δ (T.atom i 0 x) = T.atom (i+1) 0 (T.h i 0 x) := by
  apply T.atom_unique (T.δ_mem _ (T.atom_mem x))
  · intro a b
    by_cases e : a = i ∧ b = 0
    · obtain ⟨rfl,rfl⟩ := e
      rw [atom_δ_top,h]
    rw [δ_apply,atom_row _ _ _ _ (by omega),V_succ,atom_ne _ _ (by omega),map_zero,add_zero]
  rw [δ_apply,H_succ,V_zero,atom_self]
  exact add_zero _

end Table

end IsoComm.V23.Taut.Bicomplex


/-! The edge map of a double complex with exact augmented columns. -/

noncomputable section

namespace IsoComm.V23.Taut.Bicomplex

open CategoryTheory HomologicalComplex

variable {R : Type} [CommRing R] {n i j : ℕ}

structure Edge (T : Table R) (K : Cplx R) where
  app : ∀ i, K.X i →ₗ[R] T.obj i 0
  comm : ∀ i x, T.h i 0 (app i x) = app (i+1) (K.d i (i+1) x)
  inj : ∀ i, Function.Injective (app i)
  ker : ∀ i, Function.Exact (app i) (T.v i 0)
  ex : ∀ i j, Function.Exact (T.v i j) (T.v i (j+1))

namespace Edge

variable {T : Table R} {K : Cplx R} (e : Edge T K)

def component (n : ℕ) : K.X n →ₗ[R] T.slice n :=
  ((T.atom n 0).comp (e.app n)).codRestrict _ fun x => T.atom_mem (e.app n x)

lemma component_eq (n : ℕ) (x : K.X n) :
    (e.component n x).val = T.atom n 0 (e.app n x) := rfl

lemma component_comm (n : ℕ) (x : K.X n) :
    T.diff n (e.component n x) = e.component (n+1) (K.d n (n+1) x) := by
  apply Subtype.ext
  exact (T.atom_closed _ ((e.ker n _).mpr ⟨x,rfl⟩)).trans
    (congrArg (T.atom (n+1) 0) (e.comm _ _))

def incl : K ⟶ T.total where
  f n := ModuleCat.ofHom (e.component n)
  comm' := by
    intro i j h
    change i + 1 = j at h
    subst j
    rw [T.total_d]
    exact ModuleCat.hom_ext (LinearMap.ext (e.component_comm i))

lemma incl_injective (n : ℕ) : Function.Injective (e.incl.f n) := by
  intro x y h
  have z : T.atom n 0 (e.app n x) = T.atom n 0 (e.app n y) :=
    congrArg (fun v : T.slice n => v.val) h
  apply e.inj n
  simpa only [T.atom_self] using congrFun (congrFun z n) 0

end Edge

end IsoComm.V23.Taut.Bicomplex


/-! Removing the top occupied row from a cocycle modulo the edge. -/

noncomputable section

namespace IsoComm.V23.Taut.Bicomplex

open CategoryTheory HomologicalComplex

variable {R : Type} [CommRing R] {n i j : ℕ}

namespace Edge

variable {T : Table R} {K : Cplx R} (e : Edge T K)

def Below (x : T.Raw) (m : ℕ) : Prop := ∀ i j, m < j → x i j = 0

lemma top_closed {x : T.Raw} (hδ : Below (T:=T) (T.δ x) 0) (h : Below (T:=T) x j)
    (i : ℕ) : T.v i j (x i j) = 0 := by
  have eh : T.H x i (j+1) = 0 := by
    cases i with
    | zero => rfl
    | succ a => rw [T.H_succ,h a (j+1) (by omega),map_zero]
  have := hδ i (j+1) (by omega)
  rw [T.δ_apply,eh,zero_add,T.V_succ] at this
  exact this

include e in
lemma step {x : T.Raw} (hx : x ∈ T.slice n)
    (hδ : Below (T:=T) (T.δ x) 0) (h : Below (T:=T) x (j+1)) (hj : j+1 ≤ n) :
    ∃ z : T.slice (n-1), Below (T:=T) (x - T.δ z.val) j := by
  let i := n - (j+1)
  obtain ⟨y,hy⟩ := (e.ex i j _).mp (top_closed hδ h i)
  have hi : i+j = n-1 := by omega
  refine ⟨⟨T.atom i j y,by rw [← hi]; exact T.atom_mem y⟩,?_⟩
  intro a b hb
  change x a b - T.δ (T.atom i j y) a b = 0
  by_cases hb' : j+1 < b
  · rw [T.atom_δ_above _ _ _ hb',h _ _ hb',sub_self]
  have hb'' : b = j+1 := by omega
  subst b
  by_cases ha : a = i
  · subst a
    rw [T.atom_δ_top,hy,sub_self]
  rw [hx a (j+1) (by omega),T.δ_apply,T.atom_row _ _ _ (by omega),T.V_succ,
    T.atom_ne _ (Or.inl ha),map_zero,add_zero,sub_self]

include e in
lemma lower (m : ℕ) (hm : m ≤ n) (x : T.slice n)
    (hδ : Below (T:=T) (T.δ x.val) 0) (h : Below (T:=T) x.val m) :
    ∃ z : T.slice (n-1), Below (T:=T) (x.val - T.δ z.val) 0 := by
  induction m generalizing x with
  | zero => exact ⟨0,by change Below (T:=T) (x.val - T.δ 0) 0; rw [map_zero,sub_zero]; exact h⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := e.step x.property hδ h hm
    have he : n-1+1 = n := by omega
    have ez := T.δ_mem z.val z.property
    rw [he] at ez
    let y : T.slice n := ⟨x.val - T.δ z.val, (T.slice n).sub_mem x.property ez⟩
    have hd : T.δ y.val = T.δ x.val := by
      change T.δ (x.val - T.δ z.val) = _
      rw [map_sub,T.δ_δ,sub_zero]
    obtain ⟨u,hu⟩ := ih (by omega) y (by rw [hd]; exact hδ) hz
    refine ⟨z+u,?_⟩
    change Below (T:=T) (x.val - T.δ (z.val + u.val)) 0
    rw [map_add,← sub_sub]
    exact hu

end Edge

end IsoComm.V23.Taut.Bicomplex


/-! An exact augmentation of every column gives a quasi-isomorphism to the total complex. -/

noncomputable section

namespace IsoComm.V23.Taut.Bicomplex

open CategoryTheory HomologicalComplex

variable {R : Type} [CommRing R] {n i j : ℕ}

namespace Edge

variable {T : Table R} {K : Cplx R} (e : Edge T K)

lemma bottom (x : T.slice n) (hδ : Below (T:=T) (T.δ x.val) 0)
    (h : Below (T:=T) x.val 0) : ∃ y : K.X n, x = e.component n y := by
  obtain ⟨y,hy⟩ := (e.ker n _).mp (top_closed hδ h n)
  exact ⟨y,Subtype.ext (T.atom_unique x.property (fun i j => h i _ (by omega)) hy.symm)⟩

lemma reduce (x : T.slice n) (hδ : Below (T:=T) (T.δ x.val) 0) :
    ∃ (y : K.X n) (z : T.total.X (n-1)), T.total.d (n-1) n z = x - e.component n y := by
  have h : Below (T:=T) x.val n := fun i j hj => x.property i j (by omega)
  cases n with
  | zero =>
    obtain ⟨y,hy⟩ := e.bottom x hδ h
    refine ⟨y,0,?_⟩
    rw [map_zero,hy,sub_self]
    rfl
  | succ n =>
    obtain ⟨z,hz⟩ := e.lower (n+1) le_rfl x hδ h
    have hd : T.δ (x - T.diff n z).val = T.δ x.val := by
      change T.δ (x.val - T.δ z.val) = _
      rw [map_sub,T.δ_δ,sub_zero]
    obtain ⟨y,hy⟩ := e.bottom (x - T.diff n z) (by rw [hd]; exact hδ) hz
    refine ⟨y,z,?_⟩
    change T.total.d n (n+1) z = _
    rw [T.total_d,← hy,sub_sub_cancel]
    rfl

lemma descent : Descent e.incl := by
  intro n x u h
  rw [T.total_d] at h
  apply e.reduce x
  have hu : T.δ (show T.slice n from x).val = T.atom (n+1) 0 (e.app (n+1) u) :=
    congrArg (fun y : T.slice (n+1) => y.val) h
  rw [hu]
  exact fun _ _ hj => T.atom_ne _ (Or.inr hj.ne')

instance quasiIso : QuasiIso e.incl := quasi _ e.incl_injective e.descent

end Edge

end IsoComm.V23.Taut.Bicomplex


/-! Transposition of a signed double complex preserves the total complex. -/

noncomputable section

namespace IsoComm.V23.Taut.Bicomplex

open CategoryTheory HomologicalComplex

variable {R : Type} [CommRing R] {n i j : ℕ}

namespace Table

variable (T : Table R)

def flip : Table R where
  obj i j := T.obj j i
  h i j := T.v j i
  v i j := T.h j i
  hh i j := T.vv j i
  vv i j := T.hh j i
  hv i j x := (add_comm _ _).trans (T.hv j i x)

def flipSlice (n : ℕ) : T.flip.slice n →ₗ[R] T.slice n where
  toFun x := ⟨fun i j => x.val j i,fun i j hij => x.property _ _ (by omega)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flipδ (n : ℕ) (x : T.flip.slice n) :
    T.diff n (T.flipSlice n x) = T.flipSlice (n+1) (T.flip.diff n x) := by
  apply Subtype.ext
  funext i j
  change T.δ (fun i j => x.val j i) i j = T.flip.δ x.val j i
  cases i <;> cases j <;> exact add_comm (T.H (fun i j => x.val j i) _ _) (T.V (fun i j => x.val j i) _ _)

def swap : T.flip.total ⟶ T.total where
  f n := ModuleCat.ofHom (T.flipSlice n)
  comm' := by
    intro i j h
    change i + 1 = j at h
    subst j
    rw [T.total_d,T.flip.total_d]
    exact ModuleCat.hom_ext (LinearMap.ext (T.flipδ i))

def transpose : T.flip.total ≅ T.total where
  hom := T.swap
  inv := T.flip.swap
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

instance swap_iso : IsIso T.swap := T.transpose.isIso_hom

end Table

end IsoComm.V23.Taut.Bicomplex


