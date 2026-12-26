import VertexDecision.UniversalLatticeEncode

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun

namespace VertexDecision.Universal.Lattice.Time
open Trace Trace.Build
open VertexMachine.Board (Small)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word} {u a b : A → ℤ}
  {i j : A → ℕ} {x y : A → XY}

open SocketBlock Piece

theorem centerT (s : Zval w a) (p : Point w x) (up : Bool) :
    Point w fun i => center (a i) (x i) up := by
  cases up
  · exact p
  exact p.add (xyT (fixed 0) (times (fixed 1000000000) s))

theorem barAtT (s : Zval w a) (p : Point w x) (up : Bool) (v : XY) :
    Point w fun i => Bar.point (a i) (center (a i) (x i) up) v :=
  (centerT s p up).add ((Point.const v).scale s)

theorem rackT (s : Zval w a) (p : Point w x) (up : Bool) (j : Bar.Node) :
    Fast w fun i => points ((SocketBlock.corners up j).map (Bar.point (a i) (center (a i) (x i) up))) := by
  simp only [points,List.map_map]
  exact listing (SocketBlock.corners up j)
    (f:=fun i => pointCode ∘ Bar.point (a i) (center (a i) (x i) up))
    (fun v => (barAtT s p up v).emit)

theorem seamT (s : Zval w a) (p : Point w x) (up : Bool) :
    Fast w fun i => pinRows (Bar.links.map (seam (a i) (x i) up)) := by
  simp only [pinRows,List.map_map]
  apply listing Bar.links (f:=fun i => pin ∘ seam (a i) (x i) up)
  intro v
  have q := barAtT s p up (post up v)
  exact pinT (rack up (Bar.parent v)) (rack up v) q q

theorem seamsT (s : Zval w a) (p : Point w x) :
    Fast w fun i => pinRows (Bar.links.map (seam (a i) (x i) false) ++
      Bar.links.map (seam (a i) (x i) true)) := by
  apply Fast.change ((seamT s p false).cat (seamT s p true))
  intro i
  simp only [pinRows,List.map_append,VertexMachine.Board.concat]

theorem barBlockT (hu : ∀ i, 0 < u i) (h : Zval w u) (o : Point w x) (long : Bool) :
    Fast w fun i => encode (packet (u i) (hu i) long (x i)) := by
  let m : ℤ := if long then 10000000 else 0
  have r := power h 4
  have s := times (fixed 2000000000000) r
  have z := Point.const (w:=w) 0
  have v := xyT (fixed (2000000000000*m)) (times (fixed (2000000000000*1000000000)) r)
  apply encodeT (b:=fun i => packet (u i) (hu i) long (x i))
  · intro j
    cases j with
    | rack up k => exact rackT s o up k
    | stick =>
      have e := fixed (w:=w) (1000000000000*m)
      have c := times (fixed (1000000000000*1000000000)) r
      have b := times (fixed 2000000000) r
      have d := fixed (w:=w) (2*m)
      exact four z (xyT (minus e b) (plus c d)) v (xyT (plus e b) (minus c d))
    | cap =>
      have l := times (fixed 2000000) s
      exact three z (xyT l (fixed 0)) (xyT (fixed 0) l)
  · exact (pinT (rack false (.arm true 17)) stick o z).pair
      ((pinT stick cap v z).pair (seamsT s o))
  exact Fast.const (pairWords
    (encodeList ((Bar.links.map (weld false) ++ Bar.links.map (weld true)).map edge))
    (pairWords (encodeList [label (rack false .stem)]) (encodeList [label (rack true .stem)])))

end
end VertexDecision.Universal.Lattice.Time
