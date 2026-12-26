import ValidProjection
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

def Test (w : A → Word) (P : A → Prop) : Prop := Bit w (fun x => decide (P x))

theorem Test.ofBit {b : A → Bool} (p : Bit w b) (e : ∀ x, b x = true ↔ P x) :
    Test w P := p.change fun x => congrArg (fun a => [a])
      (Bool.eq_iff_iff.mpr ((e x).trans (Iff.of_eq decide_eq_true_eq).symm))

theorem Test.bit (h : Test w P) : Bit w (fun x => decide (P x)) := h

theorem Test.iff (h : Test w P) (e : ∀ x, P x ↔ Q x) : Test w Q :=
  (funext (fun x => propext (e x)) : P = Q) ▸ h

theorem Test.and (h : Test w P) (k : Test w Q) : Test w fun x => P x ∧ Q x :=
  Test.ofBit (band h.bit k.bit) (by simp)

theorem Test.or (h : Test w P) (k : Test w Q) : Test w fun x => P x ∨ Q x :=
  Test.ofBit (bor h.bit k.bit) (by simp)

theorem Test.not (h : Test w P) : Test w fun x => ¬P x :=
  Test.ofBit (bneg h.bit) (by simp)

theorem Test.imp (h : Test w P) (k : Test w Q) : Test w fun x => P x → Q x :=
  (h.not.or k).iff (by simp [imp_iff_not_or])

theorem Test.branch {f g : A → Word} (h : Test w P) (t : Fast w f) (s : Fast w g) :
    Fast w fun x => if P x then f x else g x :=
  (h.bit.branch t s).change fun x => by simp only [decide_eq_true_eq]

theorem Test.ite {R : A → Prop} (h : Test w P) (t : Test w Q) (s : Test w R) :
    Test w fun x => if P x then Q x else R x :=
  (h.branch t.bit s.bit).change fun x => by
    by_cases r : P x <;> simp [r]

theorem Test.lt {p q : A → ℚ} (s : Qval w p) (t : Qval w q) :
    Test w fun x => p x < q x :=
  Test.ofBit (Param.less s t) (by simp)

theorem Test.eqQ {p q : A → ℚ} (s : Qval w p) (t : Qval w q) :
    Test w fun x => p x = q x :=
  ((Test.lt s t).not.and (Test.lt t s).not).iff fun x => by simp only [not_lt]; exact
    ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

theorem Test.chooseQ {p q : A → ℚ} (h : Test w P) (s : Qval w p) (t : Qval w q) :
    Qval w fun x => if P x then p x else q x :=
  (h.branch s t).change fun x => by by_cases r : P x <;> simp [r]

structure Enum (w : A → Word) (I : A → Type) where
  entries : ∀ x, List (I x)
  code : ∀ x, I x → Word
  cover : ∀ x i, i ∈ entries x
  read : Rows w entries code

namespace Enum

def pair (h : Enum w I) (k : Enum w J) : Enum w (fun x => I x × J x) :=
  ⟨fun x => (h.entries x).product (k.entries x), fun x => Board.prod (h.code x) (k.code x),
    fun _ _ => List.mem_product.mpr ⟨h.cover _ _,k.cover _ _⟩,Universal.productT h.read k.read⟩

def fin {m : A → ℕ} (h : Len w m) : Enum w fun x => Fin (m x) :=
  ⟨fun x => List.finRange (m x),fun _ => key,by simp,enum h⟩

variable {d : (x : A) → I x → Prop}

theorem some (h : Enum w I)
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → I (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => h.code (j x) (i x)) →
      Test v (fun x => d (j x) (i x))) :
    Test w fun x => ∃ i, d x i := by
  apply Test.ofBit (Rows.any h.read (d:=fun x i => decide (d x i)) (fun j i m p => (s j i m p).bit))
  intro x
  simp [List.any_eq_true,h.cover]

theorem all (h : Enum w I)
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → I (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => h.code (j x) (i x)) →
      Test v (fun x => d (j x) (i x))) :
    Test w fun x => ∀ i, d x i :=
  (h.some (d:=fun x i => ¬d x i) (fun j i m p => (s j i m p).not)).not.iff (by simp)

end Enum


structure Timed (w : A → Word) {n : ℕ} (r : A → Rule n) : Prop where
  coord : ∀ i, Qval w fun x => (r x).coeff i
  strict : Test w fun x => (r x).strict

theorem Timed.combine {a b : A → Rule (n+1)} (h : Timed w a) (k : Timed w b) :
    Timed w fun x => (a x).combine (b x) := by
  have z := Test.eqQ (h.coord 0) (Param.constant 0)
  have p := (Test.lt (Param.constant 0) (h.coord 0)).and (Test.lt (k.coord 0) (Param.constant 0))
  constructor
  · intro i
    have q := subQ (mulQ (h.coord 0) (k.coord i.succ)) (mulQ (k.coord 0) (h.coord i.succ))
    refine (z.chooseQ (h.coord i.succ) (p.chooseQ q (Param.constant 0))).change fun x => ?_
    simp only [Rule.combine,Rule.rest]
    split_ifs <;> rfl
  have f : Test w fun _ => False := Fast.const _
  refine (z.ite h.strict (p.ite (h.strict.or k.strict) f)).iff fun x => ?_
  simp only [Rule.combine,Rule.rest]
  split_ifs <;> rfl

theorem feasible [∀ x, Fintype (I x)] (h : Enum w I) {s : ∀ x, I x → Rule n}
    (t : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → I (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => h.code (j x) (i x)) →
      Timed v (fun x => s (j x) (i x))) :
    Test w fun x => Rule.possible (s x) := by
  induction n generalizing I with
  | zero =>
    refine Test.iff (P:=fun x => ∀ i, ¬(s x i).strict)
      (h.all (fun j i m p => (t j i m p).strict.not)) fun x => ?_
    simp [Rule.possible,Between,Rule.eval]
  | succ n ih =>
    refine (ih (I:=fun x => I x × I x) (h.pair h)
      (s:=fun x i => (s x i.1).combine (s x i.2)) ?_).iff fun x => (Rule.projection _).symm
    intro B v j i m p
    exact (t j (fun x => (i x).1) m (left p)).combine (t j (fun x => (i x).2) m (right p))

end
end VertexMachine.Check
