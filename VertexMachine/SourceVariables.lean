import VertexMachine.SourceRows
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.RealSystem
namespace VertexMachine.Source
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}

open Board (sum prod)
open Restrict

def address {T : Type} {m n : ℕ} (r : T → Word) : Var T m n → Word :=
  sum key (sum (prod r field) (sum key (sum (prod key field) (prod key field))))

theorem address_inj {T : Type} {m n : ℕ} {r : T → Word} (i : Function.Injective r) :
    Function.Injective (address (m:=m) (n:=n) r) :=
  sum_inj key_inj (sum_inj (prod_inj i field_inj) (sum_inj key_inj
    (sum_inj (prod_inj key_inj field_inj) (prod_inj key_inj field_inj))))

theorem alphabet (p : Rows w l c) (u : Len w m) (v : Len w n) :
    Rows w (fun x => names (l x) (m x) (n x)) (fun x => address (c x)) := by
  have a : Rows w (fun _ => flags) (fun _ => field) := Fast.const _
  have b : Rows w (fun _ => tickList) (fun _ => field) := Fast.const _
  have e : Rows w (fun _ => auxList) (fun _ => field) := Fast.const _
  exact merged (enum (Len.const 5)) (merged (crossed p a) (merged (enum (v.add (Len.const 1)))
    (merged (crossed (enum v) b) (crossed (enum u) e))))

def record (p q : Bool) (a b c : Word) := p :: q :: pairWords a (pairWords b c)
def rowCode {T : Type} (r : T → Word) : Equation T → Word
  | .one i => record true false (r i) (r i) (r i)
  | .add i j k => record false true (r i) (r j) (r k)
  | .inv i j => record false false (r i) (r j) (r j)
def gateCode {T : Type} (r : T → Word) : Gate T → Word
  | .one i => record true false (r i) (r i) (r i)
  | .add i j k => record false true (r i) (r j) (r k)
  | .mul i j k => record false false (r i) (r j) (r k)

theorem recT {p q : A → Bool} {a b e : A → Word}
    (f : Bit w p) (g : Bit w q) (s : Fast w a) (t : Fast w b) (r : Fast w e) :
    Fast w (fun x => record (p x) (q x) (a x) (b x) (e x)) :=
  f.cat (g.cat (s.pair (t.pair r)))

structure Parts (w : A → Word) (p q : A → Bool) (a b e : A → Word) : Prop where
  one : Bit w p
  add : Bit w q
  first : Fast w a
  second : Fast w b
  third : Fast w e

theorem unpack {p q : A → Bool} {a b e : A → Word}
    (h : Fast w (fun x => record (p x) (q x) (a x) (b x) (e x))) :
    Parts w p q a b e :=
  ⟨h.sign,h.tail.sign,left h.tail.tail,left (right h.tail.tail),right (right h.tail.tail)⟩

section eq
variable {T : Type}
def r1 : Equation T → T
  | .one i | .add i _ _ | .inv i _ => i
def r2 : Equation T → T
  | .one i | .add _ i _ | .inv _ i => i
def r3 : Equation T → T
  | .one i | .add _ _ i | .inv _ i => i
def one : Equation T → Bool
  | .one _ => true
  | _ => false
def add : Equation T → Bool
  | .add .. => true
  | _ => false

theorem rec_eq (r : T → Word) (a : Equation T) :
    record (one a) (add a) (r (r1 a)) (r (r2 a)) (r (r3 a)) = rowCode r a := by
  cases a <;> rfl

theorem rename_eq {n : ℕ} (r : T → Fin n) (a : Equation T) :
    one a = isOne (rename r a) ∧ add a = isAdd (rename r a) ∧
    r (r1 a) = arg1 (rename r a) ∧ r (r2 a) = arg2 (rename r a) ∧
    r (r3 a) = arg3 (rename r a) := by
  cases a <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end eq

theorem number [∀ x, DecidableEq (X x)] (p : Rows w l c)
    (inj : ∀ x, Function.Injective (c x)) (all : ∀ x, covers (l x))
    {es : (x : A) → List (Equation (X x))} (q : Rows w es (fun x => rowCode (c x))) :
    EquationTime w (fun x i => rename (idAt _ (all x)) ((es x).get i)) := by
  let k (x : A) := (es x).length
  let a (x : Mark k) := (es x.1).get x.2
  have t := Rows.pick (Rows.via q Sigma.fst (outer w k)) (fun x => x.2) (idx w k)
  simp only [← rec_eq] at t
  have s := unpack t
  have listed := Rows.via p Sigma.fst (outer w k)
  have z (x : Mark k) := rename_eq (idAt _ (all x.1)) (a x)
  refine ⟨Rows.size q,Rows.size p,
    s.one.change (fun x => congrArg (fun b => [b]) (z x).1),
    s.add.change (fun x => congrArg (fun b => [b]) (z x).2.1),?_,?_,?_⟩
  · exact changeNat (index listed (fun x => inj x.1) _ s.first) fun x =>
      congrArg Fin.val (z x).2.2.1
  · exact changeNat (index listed (fun x => inj x.1) _ s.second) fun x =>
      congrArg Fin.val (z x).2.2.2.1
  · exact changeNat (index listed (fun x => inj x.1) _ s.third) fun x =>
      congrArg Fin.val (z x).2.2.2.2

end
end VertexMachine.Source
