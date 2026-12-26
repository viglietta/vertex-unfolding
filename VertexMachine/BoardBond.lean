import VertexMachine.BoardJoints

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

def portMark (p : Port) := (tag p.slot p.left,p.num)

def localPort (t : Tag × Fin 8) := Port.mk (sample t.1) t.2 t.1.2.2

def point (t : Tag × Fin 8) (k : ℤ) :=
  let p := localPort t
  delta p.owns (p.point k)

theorem point_eq (p : Port) (k : ℤ) :
    point (portMark p) k = delta p.owns (p.point k) := by
  obtain ⟨s,i,l⟩ := p
  have h : (sample (tag s l)).swap = s.swap := by cases s <;> rfl
  have q : (sample (tag s l)).bring (Rail.a i) -
      (endpoint (sample (tag s l)) l).origin 160 =
      s.bring (Rail.a i) - (endpoint s l).origin 160 := move_eq _ _ _
  simp only [point,localPort,portMark,show (tag s l).2.2 = l from rfl,
    delta,Port.point,Port.base,Port.direction,choice,designs_eq,h,
    show ∀ a : Slot, (Port.mk a i l).owns = endpoint a l from fun _ => rfl]
  have e : ∀ a b : Pt, anchor (a-b) = anchor a - anchor b :=
    fun a b => by ext <;> simp [anchor,mul_sub]
  have z := congrArg anchor q
  rw [e,e] at z
  rw [add_sub_right_comm,add_sub_right_comm _ _ (anchor (Node.origin 160 (endpoint s l))),z]

variable {Q : ∀ x, Fin (m x) → Equation (Fin (n x))} {p : ∀ x, Tap (Q x)}

theorem ownerRead (h : Fast w (fun x => tapCode (p x))) :
    Fast w (fun x => nodeWord (p x).port.owns) := by
  have q : Fast w (fun x => address (p x).addr) := left h
  have hf : Small w (fun x => (p x).addr.1) := byPairs (left q)
  have hi : Len w (fun x => (p x).addr.2.1.val) := left (right q)
  have hj : Len w (fun x => (p x).addr.2.2.1.val) := left (right (right q))
  refine (leftSmall h (fun l x => nodeWord (endpoint (readPort (p x).addr).slot l))
    (fun l => endpointRead hf hi hj l)).change fun x => ?_
  rw [readPort_addr]; rfl

theorem portSmall (h : Fast w (fun x => tapCode (p x))) :
    Small w (fun x => portMark (p x).port) := by
  have q : Fast w (fun x => address (p x).addr) := left h
  have hf : Small w (fun x => (p x).addr.1) := byPairs (left q)
  have hi : Len w (fun x => (p x).addr.2.1.val) := left (right q)
  have hk : Small w (fun x => (p x).addr.2.2.2.1) := byPairs (left (right (right (right q))))
  exact (hf.prod ((Small.bit (eqNat hi (Len.const 0))).prod (leftSmall h))).prod hk

theorem portTest (v : Node) (p : Port) (a b : Pt) :
    (v = p.owns ∧ delta v a = point (portMark p) 46 ∧ delta v b = point (portMark p) 45) ↔
    (v = p.owns ∧ a = p.point 46 ∧ b = p.point 45) := by
  by_cases e : v = p.owns
  · subst v
    simp [point_eq,delta]
  · simp [e]

def nearTap (p : Tag × Fin 8) (a b : Pt) (e : Bool) :=
  decide (e = true ∧ a = point p 46 ∧ b = point p 45)

theorem smallBond (h : EquationTime w Q) {r : B → A} (hw : Fast u (fun x => w (r x)))
    {v : B → Node} {a b : B → Pt} (q : Fast u (fun x => nodeWord (v x)))
    (ha : Small u (fun x => delta (v x) (a x)))
    (hb : Small u (fun x => delta (v x) (b x))) :
    Small u (fun x => Build.bonded (Q (r x)) (v x) (a x) (b x)) := by
  have c : Small u (fun x => catalog (n (r x)+3*m (r x)) (v x)) := smallOutline ((dim h).via r hw) q
  have t := Rows.via (tapList h) r hw
  have F (s z : Pt) : Bit u fun x => (taps (Q (r x))).data.any fun p =>
      nearTap (portMark p.port) s z (decide (v x = p.port.owns)) := by
    apply Rows.any t
    intro C y j i hs hi
    have eq := Small.bit ((q.via j hs).eq (ownerRead hi))
    exact ((portSmall hi).prod eq).post (fun z' =>
      [nearTap z'.1 s z z'.2]) |>.change fun x => by simp [nodeWord_inj.eq_iff]
  have f := (ha.prod hb).bind (fun z x => (taps (Q (r x))).data.any fun p =>
    nearTap (portMark p.port) z.1 z.2 (decide (v x = p.port.owns)))
    (fun z => Small.bit (F z.1 z.2))
  refine ((c.prod ((ha.prod hb).prod f)).map fun z =>
    localLink z.1 z.2.1.1 z.2.1.2 || z.2.2).change fun x => ?_
  simp [nearTap,portTest,Build.bonded,localLink_eq]

theorem parity (v : Node) (a : Pt) :
    decide (((delta v a).1 + (delta v a).2)%2=0) =
    decide ((a.1+a.2)%2=0) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [delta,anchor,Prod.fst_sub,Prod.snd_sub]
  constructor <;> intro e <;> omega

theorem smallEdge (h : EquationTime w Q) {r : B → A} (hw : Fast u (fun x => w (r x)))
    {v : B → Node} {a : B → Pt} (q : Fast u (fun x => nodeWord (v x)))
    (ha : Small u (fun x => delta (v x) (a x))) (j : Pole) :
    Small u fun x => edgeLabel (Q (r x)) (v x) (a x) (advance (a x) j) := by
  have b : Small u (fun x => delta (v x) (advance (a x) j)) := by
    refine (ha.map (fun p => advance p j)).change fun x => ?_
    cases j <;> ext <;> simp [Build.advance,delta] <;> omega
  have f := smallBond h hw q ha b
  have g : Small u (fun x => decide (((a x).1+(a x).2)%2=0)) :=
    (ha.map fun z => decide ((z.1+z.2)%2=0)).change fun x => parity (v x) (a x)
  unfold edgeLabel
  have l := (g.prod f).map (fun z => Trace.marking z.1 z.2)
  dsimp only at l
  exact l

end
end VertexMachine.Board
