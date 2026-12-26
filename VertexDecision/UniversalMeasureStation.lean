import VertexDecision.UniversalMeasureLayout
import VertexDecision.UniversalBeamPanel

noncomputable section
namespace VertexDecision.Universal.Measure
open Flare Ten.End UniversalWrite
open Lock.Plate (hand)
open PhysicalHinge (Direct turn turn_view turn_direct shift shift_view shift_direct)
open Ten.World (Pose)
open Branches (Turn)
open Supply.Bank (input)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d δ t : ℝ} {u : ℤ} {x y o v w : V2} {up b : Bool}

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate)
open Supply.Bank (climb)
open Brace (Job)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {L : ℚ} {h : 0 < u}
    {q : Pull} {a : Turn}

def piece : Part → SocketBlock.Piece
  | .bar => .stick
  | .top => .cap
  | .face up b => .rack up (.arm b 17)

theorem passive (h : 0 < u) (j : Job Q) (i : Part) :
    Decor.active (j.pack h (piece i)) = false := by
  cases i <;> rfl

def chosen (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (i : Part) :=
  (Beam.panel h Q large big).rest _ (passive h j i)

theorem local_choice (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (i : Part) :
    chosen j h large big i = (Beam.socket (h:=h) large big j (piece i) (passive h j i)).val := by
  have v : ¬ Device.supported j.name := by
    change ¬ (Build.Device.bar j.long = .hinge ∨ ∃ k, Build.Device.bar j.long = .check k)
    simp
  change (Beam.partAt (h:=h) large big ⟨j.name,piece i⟩ (passive h j i)).val = _
  unfold Beam.partAt
  simp only [v,↓reduceDIte]
  rfl

theorem bar_fit (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) :
    chosen j h large big .bar = Beam.plate j h (Device.range large big) false := by
  rw [local_choice]; rfl

theorem cap_fit (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) :
    chosen j h large big .top = Beam.plate j h (Device.range large big) true := by
  rw [local_choice]; rfl

theorem face_fit (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (up b : Bool) :
    chosen j h large big (.face up b) =
      j.jawplate h (Device.range large big) (Beam.tiny large) up b := by
  rw [local_choice]
  cases b <;> simp [piece,Beam.socket] <;> rfl

def rims (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) :=
  fun i => (chosen j h large big i).rim

theorem rims_eq (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) :
    rims j h large big = rim (1/L) (rate u^2) (input u j.long) := by
  funext i
  cases i with
  | bar => unfold rims; rw [bar_fit]; rfl
  | top => unfold rims; rw [cap_fit]; rfl
  | face up b => unfold rims; rw [face_fit]; rfl

def liftAt (D : Design Q (rate u)) (j : Job Q) :=
  climb (D.pos j.slot.left) (D.pos j.slot.right)

def startAt (D : Design Q (rate u)) (j : Job Q) :=
  Trace.focus j.slot j.num - ((0,50):V2) + D.pos j.slot.left

theorem spec (large : 10^9 ≤ u) (D : Design Q (rate u)) (j : Job Q) :
    Span (liftAt D j) ∧ sq2 (liftAt D j) = sq2 (input u j.long) := by
  obtain ⟨g,z⟩ := Supply.Bank.condition D j.used j.assigned
  refine ⟨⟨?_,g.lo,g.hi⟩,z⟩
  change |(D.diff j.slot).1| ≤ 1/10^10
  rcases j with ⟨z,num,long,k,e⟩
  obtain ⟨_,i,r,rfl,_⟩ := Design.bar_key e
  change |(D.diff (.diagonal i r)).1| ≤ 1/10^10
  rw [D.diag k.1 k.2]
  exact (D.sx k.1).trans (by linarith only [Beam.tiny large])

theorem simultaneous (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) :
    ∃ a : Turn, a.act (input u j.long) = liftAt D j ∧ ∀ q, Opens q →
      Arrangement (rims j h large big) (startAt D j) (liftAt D j) (input u j.long) q
        (place (startAt D j) (liftAt D j) a q) := by
  rw [rims_eq]
  obtain ⟨g,k⟩ := spec large D j
  exact realize (Device.range large big) g k _

end VertexDecision.Universal.Measure
