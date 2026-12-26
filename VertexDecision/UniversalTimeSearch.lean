import VertexDecision.UniversalTimeDarts

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR FrameRecover Scan

namespace VertexMachine.Universal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false


set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X : A → VertexMachine.Good}
  {i j : ∀ x, (X x).val.Vertices} {g h : ∀ x, (X x).val.Faces}

attribute [local instance] included side


abbrev graph (x : VertexMachine.Good) :=
  arcs (FIdx x) (VIdx x) x.val.includes (Rim.byRows x.val.includes)

abbrev arcCode (x : VertexMachine.Good) :=
  Param.edge (markCode x) (fun (_ : Unit) => [])

def switches (x : VertexMachine.Good) (z : DartsOf x × DartsOf x) :
    List (Arc (MarksOf x) Unit) :=
  if Switch z.1 z.2 then [⟨(z.1,true),(z.2,false),()⟩,⟨(z.1,false),(z.2,true),()⟩] else []

theorem arcT : Rows original graph arcCode := by
  let code (x : VertexMachine.Good) z := encodeList ((switches x z).map (arcCode x))
  have c := productT activeT activeT
  have h : Rows original (fun x => (active x).product (active x)) code := by
    apply Rows.transform c
    intro B u t i e p
    have a : dartsTime u t (fun x => (i x).1) := left p
    have b : dartsTime u t (fun x => (i x).2) := right p
    have front := (a.pair (Fast.const [true])).pair ((b.pair (Fast.const [false])).pair (Fast.const []))
    have back := (a.pair (Fast.const [false])).pair ((b.pair (Fast.const [true])).pair (Fast.const []))
    refine ((switchT a b).branch (front.pair (back.pair (Fast.const []))) (Fast.const [])).change
      fun x => ?_
    simp only [code,switches,decide_eq_true_eq]
    split <;> rfl
  exact (Rows.collect h).change fun x => Board.block _ (switches x) (arcCode x)

abbrev directionBits (x : VertexMachine.Good) :=
  signs (FIdx x) (VIdx x) x.val.includes (Rim.byRows x.val.includes)

theorem signsT (e : Fast w (fun x => original (X x))) (p : Ix w g) (k : Ix w i) (l : Ix w j) :
    Bit w fun x => directionBits (X x) (g x) (i x) (j x) := by
  have st : Fast original (fun x => markCode x (firstDart x,true)) :=
    firstT.pair (Fast.const [true])
  have count := (Len.const 2).mul (Rows.size activeT)
  have found := Param.searchT (r:=fun x => (firstDart x,true))
    (g:=fun _ (_ : Unit) => []) inject st arcT count
  have y : Fast w (fun x => markCode (X x) ((g x,i x,j x),true)) :=
    (p.pair (k.pair l)).pair (Fast.const [true])
  exact Param.visitedT (r:=fun x => (firstDart (X x),true))
    (g:=fun _ (_ : Unit) => []) (y:=fun x => ((g x,i x,j x),true))
    (fun x => inject (X x)) (st.via X e) (Rows.via found X e) y

abbrev neighbors (x : VertexMachine.Good) :=
  corners (VIdx x) x.val.includes (Rim.byRows x.val.includes) (directionBits x)

theorem portsT (e : Fast w (fun x => original (X x))) (p : Ix w g) (k : Ix w i) :
    (Ix w fun x => (neighbors (X x) (g x) (i x)).1) ∧
    (Ix w fun x => (neighbors (X x) (g x) (i x)).2) := by
  have pick (b : Bool) : Ix w fun x =>
      (VIdx (X x)).pick (fun j => Rim.byRows (X x).val.includes (i x) j ∧
        (X x).val.includes (g x) j ∧ directionBits (X x) (g x) (i x) j = b) := by
    refine Print.chooseCode (enum (access.via X e).verts) (z:=fun x => (VIdx (X x)).first)
      (p:=fun x j => decide (Rim.byRows (X x).val.includes (i x) j ∧
        (X x).val.includes (g x) j ∧ directionBits (X x) (g x) (i x) j = b)) (Fast.const []) ?_
    intro B u t j o r
    have ej := e.via t o
    have kj := extend k t o
    have pj := extend p t o
    have lj : Ix u j := r
    apply bothTests (sideT (X:=X ∘ t) ej kj lj)
    apply bothTests (includeT (X:=X ∘ t) ej pj lj)
    have bit := signsT (X:=X ∘ t) ej pj kj lj
    cases b
    · exact (bneg bit).change fun x => by simp
    exact bit.change fun x => by simp
  exact ⟨pick true,pick false⟩

end
end VertexMachine.Universal

