import VertexMachine.BoardDevices

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

def deviceNumber : Device → Fin 9
  | .check .zero => 0
  | .check .slant => 1
  | .check .low => 2
  | .check .high => 3
  | .check .lower => 4
  | .check .upper => 5
  | .hinge => 6
  | .bar true => 7
  | .bar false => 8

def deviceOfNumber : Fin 9 → Device
  | 0 => .check .zero
  | 1 => .check .slant
  | 2 => .check .low
  | 3 => .check .high
  | 4 => .check .lower
  | 5 => .check .upper
  | 6 => .hinge
  | 7 => .bar true
  | 8 => .bar false

theorem deviceOfNumber_ok (d : Device) : deviceOfNumber (deviceNumber d) = d := by
  cases d with
  | check t => cases t <;> rfl
  | bar b => cases b <;> rfl
  | hinge => rfl

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)}

def tapCode (p : Tap Q) : Word := pairWords (address p.addr) (key (deviceNumber p.dev))

def atDevice (a : Tap.Address (n+3*m)) (d : Device) : Word :=
  pairWords (address a) (key (deviceNumber d))

theorem atDevice_eq (p : Tap Q) (a : Tap.Address (n+3*m)) (e : p.port = readPort a) :
    atDevice (n:=n) (m:=m) a p.dev = tapCode p := by
  have h : p.addr = a := by
    obtain ⟨⟨s,k,l⟩, d, hp, hc⟩ := p
    obtain ⟨f,i,j,r,b⟩ := a
    change Port.mk s k l = Port.mk (slotAt f i j) r b at e
    cases e
    fin_cases f <;> rfl
  rw [←h]
  rfl

def query (Q : Fin m → Equation (Fin n)) (a : Tap.Address (n+3*m)) : Option Device :=
  if (readPort a).slot.used (n+3*m) then Build.code Q (readPort a).slot (readPort a).num
  else none

theorem query_ok (a : Tap.Address (n+3*m)) :
    emitIf (atDevice (n:=n) (m:=m) a) (query Q a) =
    emitIf tapCode (readTap Q (readPort a)) := by
  unfold query readTap
  split
  · split
    · rename_i e
      rw [e]
      rfl
    · rename_i v d e
      refine (congrArg (emitIf (atDevice (n:=n) (m:=m) a)) e).trans ?_
      exact congrArg (fun z => pairWords z []) (atDevice_eq (Q:=Q) ⟨readPort a,d,v,e⟩ a rfl)
  · rfl

end

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}
variable {r : B → A} {a : ∀ x, Tap.Address (n (r x)+3*m (r x))}

theorem deviceQuery (h : EquationTime w Q) (hw : Fast u (fun x => w (r x)))
    (ha : Fast u (fun x => address (a x))) : Small u (fun x => query (Q (r x)) (a x)) := by
  let L := fun x => n (r x)+3*m (r x)
  have hl : Len u L := (dim h).via r hw
  have hf : Small u (fun x => (a x).1) := byPairs (left ha)
  have hi : Len u (fun x => (a x).2.1.val) := left (right ha)
  have hj : Len u (fun x => (a x).2.2.1.val) := left (right (right ha))
  have hk : Small u (fun x => (a x).2.2.2.1) := byPairs (left (right (right (right ha))))
  have ht := Small.bit (less hi hl)
  have hz := Small.bit (less hj hl)
  have hp := Small.bit (less (hi.add (Len.const 1)) hl)
  have active := (hf.prod (ht.prod (hz.prod hp))).post (fun z => [mask z])
  have ok := Small.branch (f := fun x => mask ((a x).1,decide ((a x).2.1.val<L x),
    decide ((a x).2.2.1.val<L x),decide ((a x).2.1.val+1<L x)))
      active (devices h hw hi hj hf hk) (Small.const none)
  exact ok.change fun x => by
    unfold query
    exact if_congr (mask_ok _ _ _ _) rfl rfl

theorem tapList (h : EquationTime w Q) :
    Given w (fun x => taps (Q x)) (fun _ => tapCode) := by
  apply givenFilterMap (f:=fun x a => readTap (Q x) (readPort a)) (addressList (dim h))
  intro B u r a hw ha
  have q := deviceQuery h hw ha
  refine Fast.change (q (fun d x => emitIf (atDevice (n:=n (r x)) (m:=m (r x)) (a x)) d)
    (fun d => ?_)) fun x => query_ok _
  cases d with
  | none => exact Fast.const []
  | some d => exact (ha.pair (Fast.const (key (deviceNumber d)))).pair (Fast.const [])

section
variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))} {p : ∀ x, Tap (Q x)}

theorem devSmall (q : Fast w (fun x => tapCode (p x))) : Small w fun x => (p x).dev :=
  ((byPairs (f:=fun x => deviceNumber (p x).dev) (right q)).map deviceOfNumber).change
    fun _ => deviceOfNumber_ok _

theorem leftSmall (q : Fast w (fun x => tapCode (p x))) : Small w fun x => (p x).left :=
  Small.bit (right (right (right (right (left q)))))

end

def twigCode {m n : ℕ} {Q : Fin m → Equation (Fin n)} : Twigs Q → Word :=
  sigma tapCode (fun _ => sum key key)

theorem twigList (h : EquationTime w Q) :
    Given w (fun x => twigs (Q x)) (fun _ => twigCode) := by
  apply Given.sigmaRows (ts:=fun x p =>
    (Listing.fin (span p.kind)).sum (Listing.fin (size p.kind p.left))) (tapList h)
  intro B u r p _ hp
  have d := devSmall hp
  exact Given.alt (finite (d.post (fun v => rep (span v.kind))))
    (finite ((d.prod (leftSmall hp)).post (fun v => rep (size v.1.kind v.2))))

end
end VertexMachine.Board
