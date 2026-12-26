import VertexDecision.UniversalTimePolicy
import VertexMachine.Walk
import VertexMachine.BoardPieces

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

local instance included (t : VertexDecision.Table) (f : t.Faces) (k : t.Vertices) :
    Decidable (t.includes f k) := by
  unfold VertexDecision.Table.includes
  infer_instance

local instance side (t : VertexDecision.Table) : DecidableRel (Rim.byRows t.includes) := by
  intro x y
  unfold Rim.byRows
  infer_instance

abbrev FIdx (x : VertexMachine.Good) := FrameRecover.labels (positive x).1
abbrev VIdx (x : VertexMachine.Good) := FrameRecover.labels (positive x).2

theorem includeT (e : Fast w (fun x => original (X x))) (p : Ix w g) (k : Ix w i) :
    DecTime w fun x => (X x).val.includes (g x) (i x) := by
  have s := access.via X e
  refine (VertexMachine.inside (s.atRow p) k).change fun x => ?_
  exact congrArg (fun a : Bool => [a]) (Bool.eq_iff_iff.mpr (by
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact Iff.of_eq (congrFun (congrFun (PolicyPrint.includes_eq (X x).val (positive (X x))) (g x)) (i x))))

theorem sideT (e : Fast w (fun x => original (X x))) (k : Ix w i) (l : Ix w j) :
    DecTime w fun x => Rim.byRows (X x).val.includes (i x) (j x) := by
  refine (adjacentT (access.via X e) k l).change fun x => ?_
  congr 1
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  exact Hinge.adjacent_iff _ _ (by simp) (fun a b => by
    rw [← PolicyPrint.includes_eq _ (positive (X x))]
    exact Iff.rfl) _ _

theorem eitherTest {p q : A → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (q x)]
    (m : DecTime w p) (n : DecTime w q) : DecTime w fun x => p x ∨ q x :=
  (bor m n).change fun x => by simp

theorem productT {E H : A → Type} {l : ∀ x, List (E x)} {r : ∀ x, List (H x)}
    {c : ∀ x, E x → Word} {d : ∀ x, H x → Word} (s : Rows w l c) (t : Rows w r d) :
    Rows w (fun x => (l x).product (r x)) (fun x => Board.prod (c x) (d x)) := by
  let emit (x : A) (a : E x) :=
    encodeList (((r x).map (fun b => (a,b))).map (Board.prod (c x) (d x)))
  have h : Rows w l emit := by
    apply Rows.transform s
    intro B v j i hw hc
    refine Fast.change (Rows.transform (Rows.via t j hw)
      (d:=fun x b => pairWords (c (j x) (i x)) (d (j x) b))
      (fun k _ hv hd => (hc.via k hv).pair hd)) ?_
    intro x
    simp only [emit,List.map_map,Function.comp_def,Board.prod]
  exact (Rows.collect h).change fun _ => Board.block _ _ _

abbrev DartsOf (x : VertexMachine.Good) := Dart x.val.Faces x.val.Vertices
abbrev MarksOf (x : VertexMachine.Good) := Mark x.val.Faces x.val.Vertices
abbrev dartCode (x : VertexMachine.Good) : DartsOf x → Word :=
  Board.prod key (Board.prod key key)
abbrev markCode (x : VertexMachine.Good) : MarksOf x → Word :=
  Board.prod (dartCode x) (fun b => [b])

theorem inject (x : VertexMachine.Good) : Function.Injective (markCode x) :=
  Board.prod_inj (Board.prod_inj Board.key_inj (Board.prod_inj Board.key_inj Board.key_inj)) Board.bool_inj

abbrev dartsTime (w : A → Word) (X : A → VertexMachine.Good) (z : ∀ x, DartsOf (X x)) :=
  Fast w fun x => dartCode (X x) (z x)

variable {z z' : ∀ x, DartsOf (X x)}

theorem goodT (e : Fast w (fun x => original (X x))) (p : dartsTime w X z) :
    DecTime w fun x =>
      FrameRecover.Good (X x).val.includes (Rim.byRows (X x).val.includes) (z x) := by
  have a : Ix w (fun x => (z x).1) := left p
  have b : Ix w (fun x => (z x).2.1) := left (right p)
  have c : Ix w (fun x => (z x).2.2) := right (right p)
  unfold FrameRecover.Good
  exact bothTests (sideT e b c) (bothTests (includeT e a b) (includeT e a c))

theorem switchT (p : dartsTime w X z) (q : dartsTime w X z') :
    DecTime w fun x => Switch (z x) (z' x) := by
  have a : Ix w (fun x => (z x).1) := left p
  have b : Ix w (fun x => (z x).2.1) := left (right p)
  have c : Ix w (fun x => (z x).2.2) := right (right p)
  have d : Ix w (fun x => (z' x).1) := left q
  have i : Ix w (fun x => (z' x).2.1) := left (right q)
  have j : Ix w (fun x => (z' x).2.2) := right (right q)
  unfold Switch
  exact eitherTest (bothTests (matchIx a d) (bothTests (matchIx b j) (matchIx c i)))
    (eitherTest (bothTests (matchIx a d) (bothTests (matchIx b i) (diffIx c j)))
      (bothTests (diffIx a d) (bothTests (matchIx b i) (matchIx c j))))

abbrev rawDarts (x : VertexMachine.Good) := ((FIdx x).product ((VIdx x).product (VIdx x)))
abbrev okDart (x : VertexMachine.Good) := FrameRecover.Good x.val.includes (Rim.byRows x.val.includes)
abbrev firstDart (x : VertexMachine.Good) :=
  start (FIdx x) (VIdx x) x.val.includes (Rim.byRows x.val.includes)
abbrev active (x : VertexMachine.Good) :=
  darts (FIdx x) (VIdx x) x.val.includes (Rim.byRows x.val.includes)

theorem rawT : Rows original (fun x => (rawDarts x).entries) dartCode :=
  productT (enum access.faces) (productT (enum access.verts) (enum access.verts))

theorem activeT : Rows original active dartCode := by
  apply Rows.filter rawT (d:=fun x y => decide (okDart x y))
  intro B u t i e p
  exact goodT e (z:=i) p

theorem firstT : dartsTime original id firstDart := by
  refine Print.chooseCode rawT (z:=fun x => (rawDarts x).first)
    (p:=fun x y => decide (okDart x y))
    ((Fast.const []).pair ((Fast.const []).pair (Fast.const []))) ?_
  intro B u t i e p
  exact goodT e (z:=i) p

end
end VertexMachine.Universal

