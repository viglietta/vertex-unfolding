import VertexDecision.UniversalTileTimeProfiles

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

open Param (constant negQ)
variable {L : A → ℚ} {p x : A → XY} {c : A → Tool}
  {a : ∀ i, Sheet (u i) (h i) (Q i) → Bool}

theorem vertexT (d : Qval w L) (k : Fin 10) :
    ReadPoint w fun i => vertex (L i) k := by
  have a := mulQ (constant (559/80)) d
  have b := mulQ (constant (17/20)) d
  have c := mulQ (constant (77/16)) d
  have u := divQ a (addQ (constant 1) b)
  have v := divQ (subQ a (mulQ b c))
    (subQ (constant 1) (mulQ (constant (187/400)) (mulQ d d)))
  have z := subQ c (mulQ (mulQ (constant (11/20)) d) v)
  have s := mulQ (constant (33/40)) d
  have t := mulQ (constant (99/80)) d
  fin_cases k
  · exact (addQ (constant (-35/4)) u).pair u
  · exact (constant (-3/2)).pair s
  · exact (constant 0).pair (constant 0)
  · exact (subQ (constant (35/4)) v).pair z
  · exact (subQ (constant (35/4)) s).pair (constant (29/4))
  · exact (constant (35/4)).pair (constant (35/4))
  · exact (subQ (constant (35/4)) t).pair (constant 11)
  · exact (addQ (constant (-35/4)) t).pair (constant 11)
  · exact (constant (-35/4)).pair (constant (35/4))
  exact (addQ (constant (-35/4)) s).pair (constant (29/4))

theorem tineT (l : Qval w L) (k : Fin 4) (j : Fin 10) :
    ReadPoint w fun i => tine (L i) k j := by
  have r := vertexT (divQ (constant 1) l) j
  apply spinT k (y:=fun i => (1/10:ℚ) • vertex (1/L i) j)
  exact (mulQ (constant (1/10)) (left r)).pair (mulQ (constant (1/10)) (right r))

theorem forkT (l : Qval w L) (k : Fin 4) :
    Fast w fun i => UniversalRun.outline (fork (L i) k) :=
  fixedT (List.finRange 10) (fun i => tine (L i) k) (tineT l k)

theorem plateT (l : Qval w L) (t : Small w c) :
    Fast w fun i => UniversalRun.outline (plate (L i) (c i)) := by
  apply t (fun j i => UniversalRun.outline (plate (L i) j))
  rintro (m|k)
  · exact regularT l m
  exact forkT l k

end VertexDecision.Universal.TileTime
