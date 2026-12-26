import VertexMachine.SourceGadgets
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

open Restrict (Var clock src fixed tick localVar)
abbrev addr (c : (x : A) → X x → Word) (m n : A → ℕ) :=
  fun x => address (m:=m x) (n:=n x) (c x)

theorem constT (i : Fin 5) : At w (addr c m n) (fun _ => fixed i) :=
  Fast.const (false :: key i)

theorem clockT {i : (x : A) → Fin (n x + 1)} (p : Len w (fun x => (i x).val)) :
    At w (addr c m n) (fun x => clock (i x)) := (Fast.const [true,true,false]).cat p

theorem initT : Equations w (addr c m n) (fun _ => Restrict.init) := by
  unfold Restrict.init
  repeat' first | apply push | apply oneT | apply addT | exact constT _ |
    exact clockT (Len.const 0) | exact Fast.const _

theorem startT {j : (x : A) → Fin (n x)} (e : Len w (fun x => (j x).val)) :
    Equations w (addr c m n) (fun x => Restrict.start (j x)) := by
  have d (i : Restrict.Tick) : At w (addr c m n) (fun x => tick (j x) i) :=
    (Fast.const [true,true,true,false]).cat (e.pair (Fast.const (field i)))
  have p : At w (addr c m n) (fun x => clock (j x).castSucc) := clockT e
  have r : At w (addr c m n) (fun x => clock (j x).succ) := clockT (e.add (Len.const 1))
  unfold Restrict.start Restrict.step
  apply append
  · repeat' first | apply push | apply addT | assumption | exact constT _ | exact d _ | exact Fast.const _
  · apply squareT (constT _) (constT _) (d _) r
    exact fun _ => d _

variable {u0 v0 s0 : (x : A) → X x}

theorem srcT (p : At w c u0) :
    At w (addr c m n) (fun x => src (u0 x)) :=
  (Fast.const [true,false]).cat (p.pair (Fast.const (field false)))

theorem altT (p : At w c u0) :
    At w (addr c m n) (fun x => Restrict.alt (u0 x)) :=
  (Fast.const [true,false]).cat (p.pair (Fast.const (field true)))

def g1 {T : Type} : Gate T → T
  | .one i | .add i _ _ | .mul i _ _ => i
def g2 {T : Type} : Gate T → T
  | .one i | .add _ i _ | .mul _ i _ => i
def g3 {T : Type} : Gate T → T
  | .one i | .add _ _ i | .mul _ _ i => i
def gOne {T : Type} : Gate T → Bool
  | .one _ => true
  | _ => false
def gAdd {T : Type} : Gate T → Bool
  | .add .. => true
  | _ => false

theorem gate_eq {T : Type} (v : T → Word) (g : Gate T) :
    record (gOne g) (gAdd g) (v (g1 g)) (v (g2 g)) (v (g3 g)) = gateCode v g := by
  cases g <;> rfl

theorem emitT {j : (x : A) → Fin (m x)} (e : Len w (fun x => (j x).val))
    (s : Len w n) {g : (x : A) → Gate (X x)} (p : At w (fun x => gateCode (c x)) g) :
    Equations w (addr c m n) (fun x => Restrict.encode (fixed 3) (fixed 2)
      (clock (Fin.last (n x))) src (localVar (j x)) (g x)) := by
  have d (i : Restrict.Aux) : At w (addr c m n) (fun x => localVar (j x) i) :=
    (Fast.const [true,true,true,true]).cat (e.pair (Fast.const (field i)))
  have r : At w (addr c m n) (fun x => clock (Fin.last (n x))) := clockT s
  unfold At at p
  simp only [← gate_eq] at p
  have h := unpack p
  have q1 : At w (addr c m n) (fun x => src (g1 (g x))) := srcT h.first
  have q2 : At w (addr c m n) (fun x => src (g2 (g x))) := srcT h.second
  have q3 : At w (addr c m n) (fun x => src (g3 (g x))) := srcT h.third
  have a : Equations w (addr c m n) (fun x => Restrict.encode (fixed 3) (fixed 2)
      (clock (Fin.last (n x))) src (localVar (j x)) (.one (g1 (g x)))) := by
    simp only [Restrict.encode]
    repeat' first | apply push | apply addT | assumption | exact constT _ | exact d _ | exact Fast.const _
  have b : Equations w (addr c m n) (fun x => Restrict.encode (fixed 3) (fixed 2)
      (clock (Fin.last (n x))) src (localVar (j x)) (.add (g1 (g x)) (g2 (g x)) (g3 (g x)))) := by
    simp only [Restrict.encode]
    repeat' first | apply push | apply addT | assumption | exact constT _ | exact d _ | exact Fast.const _
  have z := productT (constT 3) (constT 2) q1 q2 r q3 (a:=fun x => localVar (j x)) d
  apply Fast.change (h.one.branch a (h.add.branch b z))
  intro x
  dsimp only
  cases g x <;> rfl

end
end VertexMachine.Source
