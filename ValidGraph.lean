import ValidEnumerate
import VertexMachine.Reach
import VertexMachine.PrintFamily
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR Flare Flare.Sections Relation

namespace VertexMachine.Check
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {P Q : A → Prop}
  {I J : A → Type} {n : ℕ} {r t : A → Rule n}

variable {m b : A → ℕ} {i j : ∀ x, Fin (m x)}

theorem Test.num (a : Len w m) (c : Len w b) : Test w fun x => m x = b x :=
  Test.ofBit (eqNat a c) (by simp)

theorem Test.le (a : Len w m) (c : Len w b) : Test w fun x => m x ≤ b x :=
  (Test.num (Param.subLen a c) (Len.const 0)).iff fun _ => Nat.sub_eq_zero_iff_le

theorem Test.sameIx (a : Ix w i) (c : Ix w j) : Test w fun x => i x = j x :=
  (Test.num a c).iff fun _ => Fin.val_inj

theorem Test.distinct (a : Ix w i) (c : Ix w j) : Test w fun x => i x ≠ j x :=
  (Test.sameIx a c).not

theorem two_iff {X : Type} [Fintype X] (p : X → Prop) :
    Flags.mass p = 2 ↔ ExactlyTwo p := by
  refine ⟨fun h => ?_, Flags.two p⟩
  let e : Bool ≃ {x // p x} := Fintype.equivOfCardEq (Fintype.card_bool.trans h.symm)
  refine ⟨(e false).val,(e true).val,fun q => Bool.false_ne_true (e.injective (Subtype.ext q)),?_⟩
  intro x
  constructor
  · intro m
    obtain ⟨b,eq⟩ := e.surjective ⟨x,m⟩
    cases b
    · exact .inl (congrArg Subtype.val eq.symm)
    exact .inr (congrArg Subtype.val eq.symm)
  rintro (rfl|rfl) <;> exact Subtype.property _

namespace Enum
def sum (h : Enum w I) (k : Enum w J) : Enum w (fun x => I x ⊕ J x) :=
  ⟨_, _,by
    intro x i
    cases i <;> simp [Restrict.merge,h.cover,k.cover],Source.merged h.read k.read⟩

variable {d : ∀ x, I x → Prop}

theorem mass [∀ x, Fintype (I x)] (h : Enum w I) (inj : ∀ x, Function.Injective (h.code x))
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → I (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => h.code (j x) (i x)) →
      Test v (fun x => d (j x) (i x))) :
    Len w fun x => Flags.mass (d x) := by
  have all : Print.Family w (fun x => @Finset.univ (I x) _) h.code :=
    ⟨_,h.read,by simp [h.cover]⟩
  refine changeNat ((all.filter (p:=d) (fun j i m p => (s j i m p).bit)).card inj) fun x => ?_
  rw [Flags.mass,Fintype.card_subtype]

theorem two [∀ x, Fintype (I x)] (h : Enum w I) (inj : ∀ x, Function.Injective (h.code x))
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → I (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => h.code (j x) (i x)) →
      Test v (fun x => d (j x) (i x))) :
    Test w fun x => ExactlyTwo (d x) :=
  (Test.num (h.mass inj s) (Len.const 2)).iff fun _ => two_iff _

theorem walk {edge : ∀ x, I x → I x → Prop} {a b : ∀ x, I x}
    (h : Enum w I) (inj : ∀ x, Function.Injective (h.code x))
    (p : Fast w fun x => h.code x (a x)) (q : Fast w fun x => h.code x (b x))
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i k : (x : B) → I (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => h.code (j x) (i x)) →
      Fast v (fun x => h.code (j x) (k x)) → Test v (fun x => edge (j x) (i x) (k x))) :
    Test w fun x => ReflTransGen (edge x) (a x) (b x) := by
  apply Test.ofBit (searchTime (a:=a) (b:=b) (edge:=fun x i k => decide (edge x i k))
    inj h.read p q (fun j i k m z t => (s j i k m z t).bit))
  intro x
  rw [Rim.Search.test_iff (h.cover x)]
  simp only [decide_eq_true_eq]
end Enum

end
end VertexMachine.Check
