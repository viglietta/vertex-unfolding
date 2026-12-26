import VertexDecision.AtlasInput

namespace VertexDecision.Trace.Build.Atlas
open Scan Tilt
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
attribute [local instance] Library.lab Library.test Library.rods

local instance finiteFlags : Fintype Flag :=
  Fintype.ofList [.tip,.tail,.face .top,.face .bottom,.face .left,.face .right,
    .long .top,.long .bottom,.long .left,.long .right,
    .short .top,.short .bottom,.short .left,.short .right]
    (by rintro (i|i|i|_|_) <;> try cases i
        all_goals simp)

variable {A B : Type}

def consult [DecidableEq A] (xs : List (A × B)) (x : A) (b : B) :=
  (xs.lookup x).getD b

theorem lookup_map [DecidableEq A] (f : A → B) (x : A) (ys : List A) (h : x ∈ ys) :
    (ys.map fun a => (a,f a)).lookup x = some (f x) := by
  induction ys with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : x = a
    · subst a
      simp
    · have w := ih ((List.mem_cons.mp h).resolve_left e)
      have d : (x == a) = false := by simp [e]
      simp [List.lookup,d,w]

noncomputable def records [Fintype A] (f : A → B) :=
  Finset.univ.toList.map fun a => (a,f a)

theorem consult_records [Fintype A] [DecidableEq A] (f : A → B) (x : A) (b : B) :
    consult (records f) x b = f x := by
  rw [consult,records,lookup_map _ _ _ (by simp)]
  rfl

deriving instance DecidableEq for Lock.Plate.Label

structure Catalog (I Z : Type) where
  first : I
  start : Z
  outlines : List (I × List Z)
  next : List ((I × Z × Z) × Bool)
  prior : List ((I × Z × Z) × Bool)
  points : List ((I × Bool × Z × Z) × P2)
  joints : List ((I × Flag) × Z)
  labels : List (Library.Model × I)
  marks : List ((Library.Model × Pole × Bool) × Bool)

variable {I Z : Type} [DecidableEq I] [DecidableEq Z]

def Catalog.book (a : Catalog I Z) : Book I Z where
  corners i := consult a.outlines i []
  after i x y := consult a.next (i,x,y) false
  before i x y := consult a.prior (i,x,y) false
  xy i u x y := consult a.points (i,u,x,y) (0,0)

def Catalog.connections (a : Catalog I Z) : Glue I Z :=
  ⟨a.start,fun i f => consult a.joints (i,f) a.start⟩

def Catalog.translate (a : Catalog I Z) (i : Library.Model) : I :=
  consult a.labels i a.first

def Catalog.needed (a : Catalog I Z) (i : Library.Model) (p : Pole) (b : Bool) :=
  consult a.marks (i,p,b) false

abbrev Data := Catalog M J

def Data.Agrees (a : Data) :=
  a.book = atlas ∧ a.connections = glue ∧
  a.translate = tokens.translate ∧ a.needed = tokens.needed

noncomputable def full : Data where
  first := shape none
  start := glue.seed
  outlines := records atlas.corners
  next := records (fun x => atlas.after x.1 x.2.1 x.2.2)
  prior := records (fun x => atlas.before x.1 x.2.1 x.2.2)
  points := records (fun x => atlas.xy x.1 x.2.1 x.2.2.1 x.2.2.2)
  joints := records (fun x => glue.stamp x.1 x.2)
  labels := records tokens.translate
  marks := records (fun x => tokens.needed x.1 x.2.1 x.2.2)

theorem full_agrees : full.Agrees := by
  unfold Data.Agrees Catalog.book Catalog.connections Catalog.translate Catalog.needed
  simp only [full,consult_records]
  constructor <;> simp

end VertexDecision.Trace.Build.Atlas
