import Proof.V23Stalk

/-! # Stalks of the cohomology sheaves and their endomorphisms -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper TopCat
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
attribute [local instance] HasDerivedCategory.standard
variable {R : CommRingCat.{0}}

variable (p : PrimeSpectrum R) (a : ℕ) (K L : Hyper.Complex R)

abbrev germH : AddCommGrpCat.{0} :=
  (atPrime p).obj ((homologyFunctor _ (a : ℤ)).obj (associated K))

def germHMap {K L : Hyper.Complex R} (f : K ⟶ L) : germH p a K ⟶ germH p a L :=
  (atPrime p).map ((homologyFunctor _ (a : ℤ)).map (Q.map (onChains f)))

def onStalk : germH p a K ≃+ StalkH K p a :=
  ((atPrime p).mapIso (transport a K)).addCommGroupIsoToAddEquiv.trans
    (toGerms p (H K a)).symm.toAddEquiv

variable {K L}

theorem onStalk_natural (f : K ⟶ L) (x : germH p a K) :
    onStalk p a L (germHMap p a f x) =
      LocalizedModule.map p.asIdeal.primeCompl (Hmap f a).hom (onStalk p a K x) := by
  have hw := transport_natural (R := R) a (imageMap f)
  rw [send_map] at hw
  have h := congrArg ((atPrime p).map) hw
  simp only [Functor.map_comp] at h
  apply (toGerms p (H L a)).injective
  change toGerms p (H L a) ((toGerms p (H L a)).symm _) = _
  rw [LinearEquiv.apply_symm_apply,← toGerms_map]
  change _ = (atPrime p).map (tilde.map (Hmap f a))
    (toGerms p (H K a) ((toGerms p (H K a)).symm _))
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (fun u => AddCommGrpCat.Hom.hom u x) h

variable {ι : Type}
def fixedGerms (K : Hyper.Complex R) (u : ι → (K ⟶ K)) :=
  {x : germH p a K // ∀ i, germHMap p a (u i) x = x}

theorem subsingleton_fixed (u : ι → (K ⟶ K))
    (h : ∀ x y : StalkH K p a, (∀ i, stalkAction p a (u i) x = x) →
      (∀ i, stalkAction p a (u i) y = y) → x = y) :
    Subsingleton (fixedGerms p a K u) := by
  have he (x : fixedGerms p a K u) (i : ι) :
      stalkAction p a (u i) (onStalk p a K x.val) = onStalk p a K x.val :=
    (onStalk_natural p a (u i) x.val).symm.trans (congrArg (onStalk p a K) (x.property i))
  exact ⟨fun x y => Subtype.ext ((onStalk p a K).injective (h _ _ (he x) (he y)))⟩

end IsoComm.V23.Affine
