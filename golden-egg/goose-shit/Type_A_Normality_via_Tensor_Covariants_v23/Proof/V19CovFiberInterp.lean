import Proof.V19CovFiberDiff

/-!
# Separating distinct prescribed points by polynomial velocities

Linear combinations of the vector fields on the plane can move one
chosen x-coordinate to first order and fix the others. The argument
works over any characteristic-zero residue field, also when the
y-coordinates of distinct points happen to coincide.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Fiber
variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]

lemma separate (x y : ι → k) (W : (ι → k) → Prop)
    (hadd : ∀ a b : k, ∀ f g, W f → W g → W (fun j => a * f j + b * g j))
    (hmono : ∀ u v : ℕ, W (fun j => x j ^ u * y j ^ v))
    (i : ι) (T : Finset ι) (h : ∀ j ∈ T, x i ≠ x j ∨ y i ≠ y j) :
    ∃ w : ι → k, w i = 1 ∧ (∀ j ∈ T, w j = 0) ∧
      ∀ u v : ℕ, W (fun j => w j * (x j ^ u * y j ^ v)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,rfl,by simp,fun u v => by simpa only [one_mul] using hmono u v⟩
  | @insert t T _ ih =>
    obtain ⟨w,hi,hz,hw⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨z,hz',ht⟩ : ∃ z : ι → k, (z = x ∨ z = y) ∧ z i ≠ z t := by
      rcases h t (Finset.mem_insert_self _ _) with he|he
      · exact ⟨x,.inl rfl,he⟩
      · exact ⟨y,.inr rfl,he⟩
    let a := (z i - z t)⁻¹
    let b := - a * z t
    refine ⟨fun j => a * (z j * w j) + b * w j,?_,?_,?_⟩
    · simp only [hi,mul_one]
      unfold b a
      rw [neg_mul,← sub_eq_add_neg,← mul_sub,inv_mul_cancel₀ (sub_ne_zero.mpr ht)]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · unfold b;ring
      · simp only [hz j hj,mul_zero,add_zero]
    · intro u v
      have hW : W (fun j => z j * (w j * (x j ^ u * y j ^ v))) := by
        rcases hz' with rfl|rfl
        · convert hw (u+1) v using 1
          funext j
          rw [pow_succ];ring
        · convert hw u (v+1) using 1
          funext j
          rw [pow_succ];ring
      convert hadd a b _ _ hW (hw u v) using 1
      funext j;ring

def velocity (I : Ideal A) (u : ι → A) (f : ι → k) : Prop :=
  ∃ D : Derivation k A A, (∀ a ∈ I, D a ∈ I) ∧
    ∀ j, D (u j) - algebraMap k A (f j) ∈ I ⊔ Ideal.span {u j}

lemma velocity_add (I : Ideal A) (u : ι → A) (a b : k) (f g : ι → k)
    (hf : velocity I u f) (hg : velocity I u g) :
    velocity I u (fun j => a * f j + b * g j) := by
  obtain ⟨D,hD,hf⟩ := hf
  obtain ⟨E,hE,hg⟩ := hg
  refine ⟨a • D + b • E,?_,?_⟩
  · intro z hz
    change a • D z + b • E z ∈ I
    rw [Algebra.smul_def,Algebra.smul_def]
    exact I.add_mem (I.mul_mem_left _ (hD z hz)) (I.mul_mem_left _ (hE z hz))
  · intro j
    change a • D (u j) + b • E (u j) - _ ∈ _
    rw [Algebra.smul_def,Algebra.smul_def,map_add,map_mul,map_mul,
      add_sub_add_comm,← mul_sub,← mul_sub]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hf j)) (Ideal.mul_mem_left _ _ (hg j))

lemma velocity_dim [CharZero k] [IsNoetherianRing A] (I : Ideal A) (u : ι → A)
    (x y : ι → k) (hm : ∀ a b : ℕ, velocity I u (fun j => x j ^ a * y j ^ b))
    (T : Finset ι) (ht : ∀ i ∈ T, ∀ j ∈ T, j ≠ i → x i ≠ x j ∨ y i ≠ y j) :
    ringKrullDim (A ⧸ cut I u T) + T.card ≤ ringKrullDim (A ⧸ I) := by
  classical
  apply transverse_dim (k := k)
  intro i hi
  obtain ⟨w,hi',hz,hw⟩ := separate x y (velocity I u) (velocity_add I u) hm i
    (T.erase i) (fun j hj => ht i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  obtain ⟨D,hD,hv⟩ := hw 0 0
  simp only [pow_zero,mul_one] at hv
  refine ⟨D,hD,?_,?_⟩
  · simpa only [hi',map_one] using hv i
  · intro j hj hji
    simpa only [hz j (Finset.mem_erase.mpr ⟨hji,hj⟩),map_zero,sub_zero] using hv j

end IsoComm.V19.Hilb.Fiber
