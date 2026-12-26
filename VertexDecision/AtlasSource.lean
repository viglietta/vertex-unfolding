import VertexDecision.AtlasInput

namespace VertexDecision.Trace.Build.Atlas
open Scan Cap VertexDecision.Array RealSystem
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option Elab.async false

variable {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V)

def compile {T : Type} [DecidableEq T] (d : Tokens) (b : Book M T) (c : Glue M T) :=
  let q := (Reduction.generate t).equations
  let y := input q d b c
  (y,Reduction.work t+y.work)

def limit (b : ℕ) := b^2+1+b^2+total b
def inputBase := limit 1 * area 1^3

theorem limit_growth {b : ℕ} (h : 1 ≤ b) : Pins.Growth b (limit b) (limit 1) 3 := by
  let k := Pins.Growth.constant b
  have x := (Pins.Growth.linear b).pow 2
  exact ((x.add (k 1) h).add x h).add (total_growth h) h

theorem by_length {u : ℕ} (h : 1 ≤ u) : limit (area u) ≤ inputBase*u^6 := by
  have a : 1 ≤ area u := Nat.mul_pos (by decide : 0 < 2592004992)
    (Nat.pow_pos (Nat.succ_pos _))
  have e := Nat.mul_le_mul_left (limit 1) (Nat.pow_le_pow_left (area_growth h) 3)
  rw [mul_pow,← pow_mul,← mul_assoc] at e
  exact Nat.le_trans (limit_growth a) e

theorem compile_time (d : Tokens) :
    (compile t d atlas glue).2 ≤ inputBase*(inputLength t)^6 := by
  have z := timed_input (Reduction.generate t).equations d (side_le t)
  exact (Nat.add_le_add (source_le t) z.2.2).trans (by_length (Nat.succ_pos _))

open scoped Classical
variable {m n : ℕ} (Q : Fin m → Equation (Fin n))
local notation "U" => Skeleton.Panels (boards Q)
local notation "E" => Skeleton.Arm (boards Q)
local notation "R" => Kit.Flag (printKit Q)

structure Represents (z : Numbered U E J) : Prop where
  network : z.tree = graph Q
  owners : z.panel.rows = (panelList Q).data.map (fun u => (u,ident Q u))
  links : z.arm.rows = (armList Q).data.map (fun e => (e,(armId Q e).val))
  edges : z.arm.order = order (armId Q)
  names : z.corner.rows = (flagList Q).data.map (fun x => (indexPair Q x,(flagId Q x).val))
  flags : z.corner.order = (order (flagId Q)).map (indexPair Q)
  ancestry : ∀ u, (atPanel z.output (ident Q u)).1 = some (panel Q u)
  vertices : ∀ x : R,
    (fetch z.output (ident Q x.1) (key Q x)).1 = some (vertex Q x)
  xy : ∀ (r : Constants) (x : R),
    position z.output (ident Q x.1) (key Q x) = (coordinates Q r).1 x

theorem represents (d : Tokens) : Represents Q (input Q d atlas glue) := by
  have a : (input Q d atlas glue).output = (generate atlas glue (graph Q)).1 := by
    dsimp only [input]
    rw [prepare_eq]
  obtain ⟨p,l,e,n,f⟩ := table_ids Q d
  refine ⟨prepare_eq Q d,p,l,e,n,f,?_,?_,?_⟩
  · rw [a]
    exact arcData Q
  · rw [a]
    exact localData Q
  · rw [a]
    exact fun r x => positions Q x r

theorem compiled (d : Tokens) :
    let z := compile t d atlas glue
    Represents (Reduction.generate t).equations z.1 ∧ z.2 ≤ inputBase*(inputLength t)^6 :=
  ⟨represents _ d,compile_time t d⟩

end VertexDecision.Trace.Build.Atlas
