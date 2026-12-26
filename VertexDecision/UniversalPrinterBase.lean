import VertexDecision.UniversalLatticeBatch
import VertexDecision.UniversalWireJoin
import VertexMachine.BoardTerminals
import VertexMachine.PrintRows

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board
open VertexDecision.Scan

namespace VertexDecision.Universal.Printer
open VertexDecision.Universal.Lattice Lattice.Time Trace Trace.Build Wire
open VertexDecision.Array (Equation)
noncomputable section
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {hu : ∀ x, 0 < u x} {i j n m : A → ℕ} {x y : A → XY}
  {Q : ∀ x, Fin (m x) → Equation (Fin (n x))}

theorem middleT (h : Zval w u) (p : Point w x) :
    Point w fun i => Trunk.middle (u i) (x i) := (p.scale (Time.fixed 2)).scale (factorT h)

theorem postT (h : Zval w u) (p : Point w x) (q : Point w y) :
    Point w fun i => Trunk.post (u i) (x i) (y i) :=
  (middleT h p).add ((q.sub p).scale (fortiethsT h 35))

theorem frameT {c : A → XY} (o : Point w c) (p : Point w x) (q : Point w y) :
    Fast w fun i => points (Trunk.frame (c i) (x i) (y i)) :=
  four ((o.sub p).sub q) ((o.add p).sub q) ((o.add p).add q) ((o.sub p).add q)

theorem linkT (h : Zval w u) (p : Point w x) (q : Point w y) :
    Fast w fun i => points (Trunk.link (u i) (x i) (y i)) := by
  have d := q.sub p
  have f := frameT ((p.add q).scale (factorT h)) (d.scale (fortiethsT h 3))
    ((xyT (neg d.snd) d.fst).scale (fortiethsT h 2))
  exact (postT h p q).emit.pair ((postT h q p).emit.pair f)

theorem coreT (h : Zval w u) (p : Point w x) :
    Fast w fun i => points (Trunk.core (u i) (x i)) :=
  frameT (middleT h p) (xyT (fortiethsT h 8) (Time.fixed 0)) (xyT (Time.fixed 0) (fortiethsT h 8))

def star (p : Pt) (use : Pt → Prop) :=
  List.filter (fun q => decide (use (p+q))) (Trunk.neighbors 0)

def form (u : ℤ) (p : Pt) (l : List Pt) :=
  let t := l.map (fun v => Trunk.post u p (p+v))
  if l.length = 4 then t else t ++ Trunk.core u p

theorem shape (u : ℤ) (p : Pt) (f : Pt → Prop) :
    form u p (star p f) = Trunk.tile u p f := by
  have a : Trunk.neighbors p = (Trunk.neighbors 0).map (p+·) := by
    simp [Trunk.neighbors,sub_eq_add_neg,Prod.ext_iff]
  simp only [Trunk.tile,Trunk.tips,a,List.filter_map,List.map_map,List.length_map,
    form,star,Function.comp_def]
  rfl

theorem formT (h : Zval w u) (p : Point w x) (l : List Pt) :
    Fast w fun i => points (form (u i) (x i) l) := by
  have r := listing l (f:=fun i v => pointCode (Trunk.post (u i) (x i) (x i+v)))
    (fun v => (postT h p (p.add (Point.const v))).emit)
  by_cases e : l.length = 4
  · exact r.change fun i => by simp [points,form,e,Function.comp_def]
  exact (r.cat (coreT h p)).change fun i => by
    simp only [points,form,ite_eq_right e,List.map_append,List.map_map,Function.comp_def,concat]

theorem starT {f : A → Pt → Prop}
    (e : ∀ v : Pt, Small w fun i => decide (f i (x i+v))) :
    Small w fun i => star (x i) (f i) := by
  suffices s : ∀ l : List Pt, Small w fun i => l.filter (fun v => decide (f i (x i+v))) from
    s (Trunk.neighbors 0)
  intro l
  induction l with
  | nil => exact Small.const []
  | cons a l ih =>
    exact (((e a).prod ih).map fun z => if z.1 then a::z.2 else z.2).change
      fun i => by rw [List.filter_cons]

theorem tileT {f : A → Pt → Prop} (h : Zval w u) (p : Point w x)
    (e : ∀ v : Pt, Small w fun i => decide (f i (x i+v))) :
    Fast w fun i => points (Trunk.tile (u i) (x i) (f i)) :=
  (starT e (fun l i => points (form (u i) (x i) l)) (formT h p)).change fun _ => by rw [shape]

end
end VertexDecision.Universal.Printer
