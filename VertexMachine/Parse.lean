import VertexMachine.Lists
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

open SectionF.RegisteredIteration
open VertexDecision.Binary (pack)
variable {A X : Type} {w : A → Word} {l : A → List X} {e : X → Word}
  {n : A → ℕ} {r : A → Word}

structure Skip (e : X → Word) where
  run : Word → Word
  short : Shrink run
  spec : ∀ a t, run (e a ++ t) = t

abbrev Starts (w f : A → Word) := ∃ t : A → Word, Fast w fun x => f x ++ t x

theorem whole {f : A → Word} (h : Fast w f) : Starts w f :=
  ⟨fun _ => [],h.change fun _ => (List.append_nil _).symm⟩

def unhead (s : Word) := s.drop (Bloom.Search.Binary.count s + 1)

theorem headLen (h : Fast w fun x => Binary.unary (n x) ++ r x) : Len w n :=
  changeNat h.tally fun _ => Bloom.Search.Binary.count_unary _ _

theorem unhead_eq (n : ℕ) (t : Word) : unhead (Binary.unary n ++ t) = t := by
  unfold unhead
  change (Bloom.Search.Binary.unary n ++ t).drop (Bloom.Search.Binary.count
    (Bloom.Search.Binary.unary n ++ t)+1) = _
  rw [Bloom.Search.Binary.count_unary,← Bloom.Search.Binary.unary_length n,List.drop_left]

theorem unhead_fast {s : A → Word} (h : Fast w s) : Fast w fun x => unhead (s x) :=
  h.drop (h.tally.add (Len.const 1))

def listRest (s : Skip e) (v : Word) := iter s.run (Bloom.Search.Binary.count v) (unhead v)

theorem skip_many (s : Skip e) (xs : List X) (t : Word) :
    iter s.run xs.length (xs.flatMap e ++ t) = t := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,iter_succ,s.spec,ih]

def Skip.list (s : Skip e) : Skip (pack e) where
  run := listRest s
  short := by
    constructor
    · have a := Fast.self (fun x : Word => x)
      exact ((unhead_fast a).iter s.short a.tally).done
    · intro v
      have b (k : ℕ) (z : Word) : (iter s.run k z).length ≤ z.length := by
        induction k generalizing z with
        | zero => exact le_rfl
        | succ k ih => exact (ih _).trans (s.short.size _)
      exact (b _ _).trans (by simp [unhead])
  spec xs t := by
    rw [listRest,pack,List.append_assoc,unhead_eq]
    change iter s.run (Bloom.Search.Binary.count (Bloom.Search.Binary.unary xs.length ++ _)) _ = t
    rw [Bloom.Search.Binary.count_unary,skip_many]

theorem listLen (h : Starts w (fun x => pack e (l x))) : Len w (fun x => (l x).length) := by
  obtain ⟨t,p⟩ := h
  simp only [pack,List.append_assoc] at p
  exact headLen p

theorem skipTo (s : Skip e) (xs : List X) (t : Word) (i : Fin xs.length) :
    ∃ z, iter s.run i.val (xs.flatMap e ++ t) = e (xs.get i) ++ z := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    cases i using Fin.cases with
    | zero => exact ⟨xs.flatMap e ++ t,List.append_assoc _ _ _⟩
    | succ i =>
      rw [List.flatMap_cons,List.append_assoc,Fin.val_succ,iter_succ,s.spec]
      exact ih i

theorem fetch (s : Skip e) (h : Starts w (fun x => pack e (l x)))
    (i : (x : A) → Fin (l x).length) (p : Len w fun x => (i x).val) :
    Starts w fun x => e ((l x).get (i x)) := by
  obtain ⟨t,v⟩ := h
  have q := unhead_fast v
  simp only [pack,List.append_assoc,unhead_eq] at q
  choose z f using fun x => skipTo s (l x) (t x) (i x)
  exact ⟨z,(q.iter s.short p).change f⟩

abbrev raw := Bloom.Search.Binary.number

theorem read_eq (n : ℕ) (t : Word) : raw (Binary.number n ++ t) = (n,t) := by
  have e : Binary.number n = Bloom.Target.natural n := by
    simp only [codeEq,Bloom.Search.Binary.natural,Bloom.Target.natural,
      Bloom.Search.Binary.field_eq,Bloom.Search.Binary.unary,List.replicate_succ,List.cons_append,List.append_assoc]
    rfl
  rw [e]
  exact Bloom.Search.Binary.number_read _ _

def skipN : Skip Binary.number where
  run v := (raw v).2
  short := ⟨(Fast.self (fun v : Word => v)).numTail.done, fun v => by simp [raw,Bloom.Search.Binary.number]⟩
  spec n t := congrArg Prod.snd (read_eq n t)

def skipZ : Skip Binary.integer where
  run v := (raw v.tail).2
  short := ⟨(Fast.self (fun v : Word => v)).tail.numTail.done, fun v =>
    (skipN.short.size v.tail).trans (by simp)⟩
  spec n t := congrArg Prod.snd (read_eq n.natAbs t)

def skipP : Skip Binary.point where
  run v := skipZ.run (skipZ.run (skipZ.run v))
  short := ⟨skipZ.short.time.comp (skipZ.short.time.comp skipZ.short.time),
    fun v => (skipZ.short.size _).trans ((skipZ.short.size _).trans (skipZ.short.size v))⟩
  spec p t := by simp only [Binary.point,List.append_assoc,skipZ.spec]

theorem readMagnitude (h : Starts w (fun x => Binary.number (n x))) {b : A → ℕ}
    (p : Len w b) (e : ∀ x, n x ≤ b x) : Len w n := by
  obtain ⟨t,q⟩ := h
  refine changeNat (q.capped p) fun x => ?_
  rw [show Bloom.Search.Binary.number (Binary.number (n x) ++ t x) = (n x,t x) from read_eq _ _]
  exact min_eq_left (e x)

end
end VertexMachine
