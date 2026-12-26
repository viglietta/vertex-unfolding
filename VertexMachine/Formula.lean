import VertexMachine.Lists
import VertexDecision.HingeTable
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {X Y : Type} {m : ℕ}

def emitTerm (r : X → ℕ) : Term X → Word
  | .var i => false :: false :: Binary.number (r i)
  | .int z => false :: true :: Binary.integer z
  | .add a b => true :: false :: false :: (emitTerm r a ++ emitTerm r b)
  | .sub a b => true :: false :: true :: (emitTerm r a ++ emitTerm r b)
  | .mul a b => true :: true :: (emitTerm r a ++ emitTerm r b)

def emitClause (r : X → ℕ) : Formula X → Word
  | .const b => false :: false :: b :: []
  | .eq a b => false :: true :: false :: (emitTerm r a ++ emitTerm r b)
  | .le a b => false :: true :: true :: (emitTerm r a ++ emitTerm r b)
  | .lt a b => true :: false :: false :: (emitTerm r a ++ emitTerm r b)
  | .and a b => true :: false :: true :: (emitClause r a ++ emitClause r b)
  | .or a b => true :: true :: (emitClause r a ++ emitClause r b)

theorem renamedTerm (r : X ≃ Fin m) (t : Term X) :
    Binary.term (t.rename r) = emitTerm (fun i => (r i).val) t := by
  induction t <;> simp [Binary.term,Term.rename,emitTerm, *]

theorem renamed (r : X ≃ Fin m) (t : Formula X) :
    Binary.body (t.rename r) = emitClause (fun i => (r i).val) t := by
  induction t <;> simp [Binary.body,Formula.rename,emitClause,renamedTerm, *]

theorem mappedTerm (r : Y → ℕ) (g : X → Y) (t : Term X) :
    emitTerm r (t.mapVars g) = emitTerm (fun i => r (g i)) t := by
  induction t <;> simp [Term.mapVars,emitTerm, *]

theorem mapped (r : Y → ℕ) (g : X → Y) (t : Formula X) :
    emitClause r (t.mapVars g) = emitClause (fun i => r (g i)) t := by
  induction t <;> simp [Formula.mapVars,emitClause,mappedTerm, *]

theorem all_word (r : X → ℕ) (l : List Y) (t : Y → Formula X) :
    emitClause r (allOf l t) =
      (l.flatMap fun i => [true,false,true] ++ emitClause r (t i)) ++ [false,false,true] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change emitClause r (.and (t i) (allOf l t)) = _
    rw [emitClause,ih,List.flatMap_cons,List.append_assoc,List.append_assoc]
    rfl

theorem some_word (r : X → ℕ) (l : List Y) (t : Y → Formula X) :
    emitClause r (someOf l t) =
      (l.flatMap fun i => [true,true] ++ emitClause r (t i)) ++ [false,false,false] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change emitClause r (.or (t i) (someOf l t)) = _
    rw [emitClause,ih,List.flatMap_cons,List.append_assoc,List.append_assoc]
    rfl

variable {A : Type} {w : A → Word} {T : A → Type} {r : (x : A) → T x → ℕ}
abbrev ExprTime (w : A → Word) {T : A → Type} (r : (x : A) → T x → ℕ)
    (t : (x : A) → Term (T x)) : Prop := Fast w (fun x => emitTerm (r x) (t x))

abbrev ClauseTime (w : A → Word) {T : A → Type} (r : (x : A) → T x → ℕ)
    (t : (x : A) → Formula (T x)) : Prop := Fast w (fun x => emitClause (r x) (t x))

variable {p q : (x : A) → Term (T x)} {s t : (x : A) → Formula (T x)}

theorem varT {i : (x : A) → T x} (h : Len w fun x => r x (i x)) :
    ExprTime w r fun x => .var (i x) := (Fast.const [false,false]).cat (emitNat h)
theorem intT {i : A → ℤ} (h : Zval w i) :
    ExprTime w r fun x => .int (i x) := (Fast.const [false,true]).cat (emitInt h)
theorem boolT {b : A → Bool} (h : Bit w b) :
    ClauseTime w r fun x => .const (b x) := (Fast.const [false,false]).cat h
theorem addT (h : ExprTime w r p) (g : ExprTime w r q) :
    ExprTime w r fun x => .add (p x) (q x) :=
  (Fast.const [true,false,false]).cat (h.cat g)
theorem subT (h : ExprTime w r p) (g : ExprTime w r q) :
    ExprTime w r fun x => .sub (p x) (q x) :=
  (Fast.const [true,false,true]).cat (h.cat g)
theorem mulT (h : ExprTime w r p) (g : ExprTime w r q) :
    ExprTime w r fun x => .mul (p x) (q x) :=
  (Fast.const [true,true]).cat (h.cat g)
theorem eqT (h : ExprTime w r p) (g : ExprTime w r q) :
    ClauseTime w r fun x => .eq (p x) (q x) :=
  (Fast.const [false,true,false]).cat (h.cat g)
theorem leT (h : ExprTime w r p) (g : ExprTime w r q) :
    ClauseTime w r fun x => .le (p x) (q x) :=
  (Fast.const [false,true,true]).cat (h.cat g)
theorem ltT (h : ExprTime w r p) (g : ExprTime w r q) :
    ClauseTime w r fun x => .lt (p x) (q x) :=
  (Fast.const [true,false,false]).cat (h.cat g)
theorem andT (h : ClauseTime w r s) (g : ClauseTime w r t) :
    ClauseTime w r fun x => .and (s x) (t x) :=
  (Fast.const [true,false,true]).cat (h.cat g)
theorem orT (h : ClauseTime w r s) (g : ClauseTime w r t) :
    ClauseTime w r fun x => .or (s x) (t x) :=
  (Fast.const [true,true]).cat (h.cat g)

theorem allT {D : A → Type} {l : (x : A) → List (D x)} {c : (x : A) → D x → Word}
    {d : (x : A) → D x → Formula (T x)} (h : Rows w l c)
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → D (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      ClauseTime v (fun x => r (j x)) (fun x => d (j x) (i x))) :
    ClauseTime w r fun x => allOf (l x) (d x) := by
  have u := Rows.transform h (d:=fun x i => [true,false,true] ++ emitClause (r x) (d x i))
    (fun j i p q => (Fast.const _).cat (s j i p q))
  exact ((Rows.collect u).cat (Fast.const [false,false,true])).change fun _ => (all_word _ _ _).symm

theorem someT {D : A → Type} {l : (x : A) → List (D x)} {c : (x : A) → D x → Word}
    {d : (x : A) → D x → Formula (T x)} (h : Rows w l c)
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → D (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      ClauseTime v (fun x => r (j x)) (fun x => d (j x) (i x))) :
    ClauseTime w r fun x => someOf (l x) (d x) := by
  have u := Rows.transform h (d:=fun x i => [true,true] ++ emitClause (r x) (d x i))
    (fun j i p q => (Fast.const _).cat (s j i p q))
  exact ((Rows.collect u).cat (Fast.const [false,false,false])).change fun _ => (some_word _ _ _).symm

end
end VertexMachine
