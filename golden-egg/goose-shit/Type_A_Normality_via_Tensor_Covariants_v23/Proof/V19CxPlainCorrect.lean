import Proof.V19CxPlainProbe

/-!
# Polynomial correction of a compatible untwisted family
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Bock Compress Incidence

variable (rep : Fin m → Fin m) (D : Finset (Fin m))

def Presents (f : Fin (count n m) → K n m) (p : R n m) : Prop :=
  ∀ a, f a - embed n m p ∈ part rep D {a}

lemma presents_iff (f : Fin (count n m) → K n m) :
    ComesFrom (plain m (∅ : Finset (Fin n))) (diffs n rep D) f ↔
      ∃ p, Presents rep D f p := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨p,_,hp⟩ := (global_plain (J:=∅)).mp g.property
    exact ⟨p,fun a => by rw [hp]; exact hg a⟩
  · rintro ⟨p,hp⟩
    exact ⟨⟨_,global_plain.mpr ⟨p,by simp,rfl⟩⟩,hp⟩

section
variable {rep D} {f : Fin (count n m) → K n m} {p q : R n m}

lemma Presents.smul (hp : Presents rep D f p) (r : R n m) :
    Presents rep D (r • f) (r * p) := by
  intro a
  rw [Pi.smul_apply,map_mul,← show r • embed n m p = embed n m r * embed n m p
    from Algebra.smul_def _ _,← smul_sub]
  exact (part rep D _).smul_mem r (hp a)

lemma Presents.unique (hp : Presents rep D f p) (hq : Presents rep D f q)
    (hr : ∀ i ∈ D, rep i ∉ D) : cut rep D n p = cut rep D n q := by
  rw [← sub_eq_zero,← map_sub]
  apply part_x _ _ _ hr
  rw [map_sub]
  simpa only [sub_sub_sub_cancel_left] using sub_mem (hq (xindex n m)) (hp (xindex n m))

lemma Presents.zero (hp : Presents rep D f p) (hr : ∀ i ∈ D, rep i ∉ D)
    (h : cut rep D n p = 0) (a : Fin (count n m)) : f a ∈ part rep D {a} := by
  have h' := part_embed rep D ((mem_diffs rep D hr _).mpr h) {a}
  simpa only [sub_add_cancel] using add_mem (hp a) h'

lemma Presents.congr (hp : Presents rep D f p) (hr : ∀ i ∈ D, rep i ∉ D)
    (h : cut rep D n p = cut rep D n q) : Presents rep D f q := by
  intro a
  rw [← sub_add_sub_cancel (f a) (embed n m p)]
  refine add_mem (hp a) ?_
  rw [← map_sub]
  exact part_embed _ _ ((mem_diffs rep D hr _).mpr (by rw [map_sub,h,sub_self])) _

end

lemma correction (hd : D.Nonempty) (hr : ∀ i ∈ D, rep i ∉ D)
    {f : Fin (count n m) → K n m}
    (hf : Matches (plain m (∅ : Finset (Fin n))) (diffs n rep D) f)
    (h : ∀ i ∈ D, ComesFrom (plain m (∅ : Finset (Fin n))) (diffs n rep D)
      (dx n rep i • f)) :
    ∃ p : R n m, ∀ i ∈ D, Presents rep D (dx n rep i • f) (dx n rep i * p) := by
  have hw (i : Fin m) : ∃ p, i ∈ D → Presents rep D (dx n rep i • f) p := by
    by_cases hi : i ∈ D
    · obtain ⟨p,hp⟩ := (presents_iff rep D _).mp (h i hi)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun hi' => (hi hi').elim⟩
  choose g hg using hw
  have he (i : Fin m) (hi : i ∈ D) (j : Fin m) (hj : j ∈ D) :
      dx n rep i * cut rep D n (g j) = dx n rep j * cut rep D n (g i) := by
    have h1 := (hg j hj).smul (dx n rep i)
    have h2 := (hg i hi).smul (dx n rep j)
    rw [smul_comm] at h2
    simpa only [map_mul,cut_dx] using h1.unique h2 hr
  have hs (i : Fin m) (hi : D = {i}) : closeBoth rep D n (g i) = 0 := by
    have hi' : i ∈ D := by simp [hi]
    apply part_y rep D _ hr
    have hm := part_dx rep D hi' (show f (yindex n m) ∈ sections (ys n m) ∅
      from hf.1 (yindex n m))
    have ht := hg i hi' (yindex n m)
    rw [Pi.smul_apply] at ht
    simpa only [sub_sub_cancel] using sub_mem hm ht
  obtain ⟨p,hp⟩ := solve_relations rep D hd hr g he hs
  exact ⟨p,fun i hi => (hg i hi).congr hr (by rw [map_mul,cut_dx,hp i hi])⟩


theorem plain_noClass (n m : ℕ) : NoClass (plain m (∅ : Finset (Fin n))) := by
  intro rep D hd hr f hf h
  obtain ⟨p,hp⟩ := correction rep D hd hr hf h
  let g : globs (plain m (∅ : Finset (Fin n))) :=
    ⟨embed n m p,global_plain.mpr ⟨p,by simp,rfl⟩⟩
  refine ⟨g,vanish_all rep D hd hr (hf.correct g) ?_⟩
  intro i hi a
  have ht := hp i hi a
  rw [Pi.smul_apply,map_mul] at ht
  rw [smul_sub,Algebra.smul_def (dx n rep i) g.val]
  exact ht

theorem plain_acyclic (n m : ℕ) :
    ∀ a, (augment (plain m (∅ : Finset (Fin n))) (K n m)).Exact [] a :=
  plain_acyclic_of_noClass _ (plain_noClass n m)

theorem plain_glue (hr : ∀ i ∈ D, rep i ∉ D)
    {f : Fin (count n m) → K n m}
    (hf : Matches (plain m (∅ : Finset (Fin n))) (diffs n rep D) f) :
    ∃ p, Presents rep D f p := by
  let X := plain m (∅ : Finset (Fin n))
  have he : (augment X (K n m)).Reg (diffs n rep D) :=
    reg_term X _ (plain_reg ∅ rep D hr)
  have hex : (augment X (K n m)).Exact (diffs n rep D) 0 :=
    (augment X (K n m)).exact_append (L:=[]) (diffs n rep D) he (plain_acyclic n m) 0
  exact (presents_iff rep D _).mp (glues X (K n m) _ hex hf)

theorem plain_empty (P : Ideal (R n m)) [P.IsPrime] (a : ℕ) (ha : 0 < a) :
    Subsingleton ((plain m (∅ : Finset (Fin n))).H P.primeCompl a) :=
  Bock.subsingleton _ (K n m) P a ha (plain_acyclic n m a)


end IsoComm.V19.Hilb.Curve
