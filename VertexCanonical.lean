import VertexDecode
import VertexDecision.ReadTable

namespace VertexMachine
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredIteration
open VertexDecision ETR
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option Elab.async false

theorem table_injective : Function.Injective Binary.table :=
  Function.LeftInverse.injective Syntax.decode_ok

theorem canonical : Fast id (fun x : Word => [decide (∃ t : Table, Binary.table t = x)]) := by
  apply (Syntax.reencode.eq (Fast.self id)).change
  intro w
  have h : (∃ t : Table, Binary.table t = w) ↔ Binary.table (Syntax.decode w) = w := by
    constructor
    · rintro ⟨t,rfl⟩
      rw [Syntax.decode_ok]
    · intro a
      exact ⟨_,a⟩
  simp [h]

theorem check_table {p : Table → Prop} (test : Bit Binary.table (fun t => decide (p t))) :
    Bit id (fun w : Word => decide (∃ x : Table, Binary.table x = w ∧ p x)) := by
  obtain ⟨f,t,ok⟩ := test
  have c : Bit id (fun w : Word => decide (∃ x : Table, Binary.table x = w)) := canonical
  apply (c.branch ((Fast.self id).call t) (Bit.const false)).change
  intro w
  simp only [decide_eq_true_eq]
  split
  · rename_i yes
    obtain ⟨x,rfl⟩ := yes
    rw [id_eq,ok]
    have e : (∃ y : Table, Binary.table y = Binary.table x ∧ p y) ↔ p x := by
      simp only [table_injective.eq_iff,exists_eq_left]
    simp [e]
  · rename_i no
    have e : ¬∃ x : Table, Binary.table x = w ∧ p x := fun ⟨x,h,_⟩ => no ⟨x,h⟩
    simp [e]

namespace Syntax
open Bloom.Search.Binary (count)
variable {A X : Type} {w f : A → Word} {e : X → Word} {n : A → ℕ}

theorem collect (s : Skip e) (r : Word → X) (g : ℕ → X → Word)
    (p : ∀ {B : Type} {b u : B → Word} {k : B → ℕ}, Fast b u → Len b k →
      Fast b (fun x => g (k x) (r (u x))))
    (h : Fast w f) (l : Len w n) :
    Fast w (fun x => (many s r (f x)).flatMap (g (n x))) := by
  let m x := count (f x)
  have q := ((unhead_fast h).lift m).iter s.short (idx w m)
  apply (loop h.tally (p q (l.lift m))).change
  intro u
  simp only [many,List.flatMap_map]

def bad (k j : ℕ) : Word := if j < k then [] else [true]
def badRow (k : ℕ) (r : List ℕ) := r.flatMap (bad k)
def issues (x : Table) := x.rows.flatMap (badRow x.coordinates.length)

theorem bad_time (h : Fast w f) (l : Len w n) :
    Fast w fun x => bad (n x) (nat (f x)) := by
  apply ((eqNat (h.capped l) l).branch (Fast.const [true]) (Fast.const [])).change
  intro x
  simp only [decide_eq_true_eq]
  change (if min (nat (f x)) (n x) = n x then [true] else []) =
    (if nat (f x) < n x then [] else [true])
  split <;> split <;> first | rfl | omega

theorem issues_time : Fast id (fun v : Word => issues (decode v)) := by
  have h := Fast.self (id : Word → Word)
  have l : Len id (fun v => (decode v).coordinates.length) := by
    apply changeNat h.tally
    intro w
    simp only [id_eq,decode,many,List.length_map,List.length_finRange]
  exact collect skipN.list _ badRow (collect skipN _ bad bad_time)
    (h.call skipP.list.short.time) l

theorem issues_ok (x : Table) :
    issues x = [] ↔ ∀ r ∈ x.rows, ∀ i ∈ r, i < x.coordinates.length := by
  simp [issues,badRow,bad,List.flatMap_eq_nil_iff]

end Syntax

theorem in_range :
    Bit Binary.table (fun x => decide (∀ r ∈ x.rows, ∀ i ∈ r, i < x.coordinates.length)) := by
  have p := Syntax.issues_time.via Binary.table (Fast.self Binary.table)
  apply (p.eq (Fast.const [])).change
  intro x
  simp [Syntax.decode_ok,Syntax.issues_ok]

theorem in_range_iff {t : Table} :
    (∀ r ∈ t.rows, ∀ i ∈ r, i < t.coordinates.length) ↔
      ∀ i : t.Faces, t.rows.get i =
        (((t.rows.get i).filterMap (Table.decode t.coordinates.length)).map Fin.val) := by
  constructor
  · intro h i
    have g := h _ (List.get_mem t.rows i)
    generalize t.rows.get i = r at g ⊢
    induction r with
    | nil => rfl
    | cons a r ih =>
      have a₀ := g a List.mem_cons_self
      have r₀ := ih (fun x e => g x (List.mem_cons_of_mem _ e))
      simp only [List.filterMap_cons,Table.decode,dite_eq_left a₀]
      exact congrArg (a :: ·) r₀
  · intro h r e a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp e
    rw [h i] at ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact j.isLt

end
end VertexMachine
