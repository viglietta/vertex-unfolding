import VertexMachine.SourceRename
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

open Circuit
open Board (sum)
variable {P Q : (x : A) → Plan (Fin (n x))}

theorem singleT (o : Op) (p : Ready w P) :
    Ready w (fun x => Plan.single (P x) o) := by
  let f (x : A) := Sum.map (id : Fin (n x) → _) (@some (P x).make.Var)
  let e (x : A) := wire (Plan.single (P x) o)
  have eq : ∀ x i, e x (f x i) = inject false (wire (P x) i) := by
    intro x i; cases i <;> rfl
  have r := liftRows (f:=f) (d:=e) false (gatesT p) eq
  let a (x : A) := f x (P x).make.out
  have h : Fast w (fun x => e x (a x)) :=
    (injectT false (outT p)).change fun x => (eq x _).symm
  have t := relationT (c:=e) (i:=a) (j:=a) (k:=fun _ => .inr none) o h h (Fast.const [true])
  have v := Rows.transform (slotsT p) (d:=fun x i => false :: slot (P x) i)
    (fun _ _ _ b => (Fast.const [false]).cat b)
  apply ((Fast.const [true]).pair (((Fast.const []).pair v).pair (t.pair r))).change
  intro x
  have z : (P x).make.en.names.map (fun i => false :: slot (P x) i) =
      ((P x).make.en.names.map some).map (slot (Plan.single (P x) o)) := by
    erw [List.map_map]; rfl
  rw [z]
  rfl

theorem pairT' (o : Op) (p : Ready w P) (q : Ready w Q) :
    Ready w (fun x => Plan.pair (P x) (Q x) o) := by
  let f (x : A) := Circuit.left (P x).make (Q x).make
  let g (x : A) := Circuit.right (P x).make (Q x).make
  let e (x : A) := wire (Plan.pair (P x) (Q x) o)
  have eq : ∀ x i, e x (f x i) = inject false (wire (P x) i) := by
    intro x i; cases i <;> rfl
  have eq' : ∀ x i, e x (g x i) = inject true (wire (Q x) i) := by
    intro x i; cases i <;> rfl
  have r := liftRows (f:=f) (d:=e) false (gatesT p) eq
  have s := liftRows (f:=g) (d:=e) true (gatesT q) eq'
  let a (x : A) := f x (P x).make.out
  let b (x : A) := g x (Q x).make.out
  have h : Fast w (fun x => e x (a x)) :=
    (injectT false (outT p)).change fun x => (eq x _).symm
  have i : Fast w (fun x => e x (b x)) :=
    (injectT true (outT q)).change fun x => (eq' x _).symm
  have t := relationT (c:=e) (i:=a) (j:=b) (k:=fun _ => .inr none) o h i (Fast.const [true])
  have v := merged (slotsT p) (slotsT q)
  apply ((Fast.const [true]).pair (((Fast.const []).pair v).pair (t.pair (append r s)))).change
  intro x
  let l := Restrict.merge (P x).make.en.names (Q x).make.en.names
  have z : l.map (sum (slot (P x)) (slot (Q x))) =
      (l.map some).map (slot (Plan.pair (P x) (Q x) o)) := by
    erw [List.map_map]
    congr 1
    funext i; cases i <;> rfl
  rw [z]
  rfl

end
end VertexMachine.Source
