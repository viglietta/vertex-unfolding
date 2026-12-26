import VertexDecision.AtlasLinks
import VertexDecision.FrontGrowth

namespace VertexDecision.Trace.Build.Atlas
open Scan Tilt

def position {J : Type} [DecidableEq J] (z : Output J) (u : ℕ) (x : J) : P2 :=
  ((fetch z u x).1.map Corner.xy).getD (0,0)

def load {J : Type} [DecidableEq J] (z : Output J) :=
  let l := z.tree.map (fun p => (atPanel z p.owner).2)
  let k := z.localPos.map (fun p => (fetch z p.owner p.name).2)
  l.sum + k.sum

theorem load_le {J : Type} [DecidableEq J] (z : Output J) {p q : ℕ}
    (a : z.tree.length ≤ p) (b : z.localPos.length ≤ q)
    (c : ∀ u, (atPanel z u).2 ≤ p+1)
    (d : ∀ u x, (fetch z u x).2 ≤ q+1) :
    load z ≤ p*(p+1)+q*(q+1) := by
  have s := sum_bound z.tree (fun i => (atPanel z i.owner).2) (p+1) (fun i _ => c i.owner)
  have w := sum_bound z.localPos (fun i => (fetch z i.owner i.name).2) (q+1)
    (fun i _ => d i.owner i.name)
  exact Nat.add_le_add (s.trans (Nat.mul_le_mul_right _ a)) (w.trans (Nat.mul_le_mul_right _ b))

def generate {I J : Type} [DecidableEq J] (b : Book I J) (c : Glue I J) (g : Graph I) :=
  let o := launch b c g
  (o.1,o.2+load o.1)

end VertexDecision.Trace.Build.Atlas

noncomputable section
namespace VertexDecision.Trace.Build.Atlas
open Flare Cap Tilt Lock VertexDecision.Array Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false

attribute [local instance] Library.lab Library.test Library.rods

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))
local notation "A" => printKit Q
local notation "U" => Skeleton.Panels (boards Q)
local notation "R" => Kit.Flag (printKit Q)

local notation "startPt" => westAnchor Q fixed_tiny
local notation "es" => order (armId Q)


local notation "out" => Prod.fst (build atlas (source Q))
local notation "draw" => generate atlas glue (graph Q)

def rate (b : ℕ) :=
  budget b + 10*b*8 + 1 + (9*b*(9*b+1)+162*b*(162*b+1))

theorem rate_growth {b : ℕ} (h : 1 ≤ b) : Pins.Growth b (rate b) (rate 1) 3 := by
  let v := Pins.Growth.linear b
  let k := Pins.Growth.constant b
  have p := (k 9).mul v
  have x := (k 162).mul v
  have y : Pins.Growth b (budget b) (budget 1) 3 := effort_growth h
  have a := (y.add (((k 10).mul v).mul (k 8)) h).add (k 1) h
  exact a.add ((p.mul (p.add (k 1) h)).add (x.mul (x.add (k 1) h)) h) h


theorem draw_ok {b : ℕ} (v : panelBudget (n+3*m) ≤ b) :
    (draw).1 = out ∧ (draw).2 ≤ rate b := by
  unfold generate
  rw [launch_eq]
  have g := effort Q v
  have l := row_count atlas (source Q) (width_ok Q)
  have p : (out).tree.length ≤ 9*b :=
    l.1.trans_le ((roster_length Q).trans_le ((panels_bound Q).trans (Nat.mul_le_mul_left _ v)))
  have f : (out).localPos.length ≤ 162*b := by
    have t := l.2
    rw [← l.1] at t
    exact t.trans ((Nat.mul_le_mul_right _ p).trans_eq (by ring))
  have d : (es).length ≤ 10*b := by
    rw [order_size,← (armList Q).length]
    exact ((List.dedup_sublist _).length_le).trans
      ((arms_bound Q).trans (Nat.mul_le_mul_left _ v))
  refine ⟨rfl,Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add g.1 (Nat.mul_le_mul_right _ d)) le_rfl)
    (load_le out p f g.2.1 g.2.2)⟩

theorem positions (x : R) (d : Constants) :
    position (draw).1 (ident Q x.1) (key Q x) = (coordinates Q d).1 x := by
  unfold generate
  rw [launch_eq]
  dsimp only [position]
  rw [find_corner,← coordinate]
  rfl

theorem arcData (u : U) :
    (atPanel (draw).1 (ident Q u)).1 = some (panel Q u) := by
  unfold generate
  rw [launch_eq]
  exact find_panel Q u

theorem localData (x : R) :
    (fetch (draw).1 (ident Q x.1) (key Q x)).1 = some (vertex Q x) := by
  unfold generate
  rw [launch_eq]
  exact find_corner Q x


theorem emitted {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V) :
    let z := (Reduction.generate t).equations
    let f := generate atlas glue (graph z)
    let b := area (inputLength t)
    f.2 ≤ rate b ∧
    (∀ u, (atPanel f.1 (ident z u)).1 = some (panel z u)) ∧
    (∀ x : (printKit z).Flag, (fetch f.1 (ident z x.1) (key z x)).1 = some (vertex z x)) ∧
    ∀ (d : Constants) (x : (printKit z).Flag),
      position f.1 (ident z x.1) (key z x) = (coordinates z d).1 x := by
  intro z
  exact ⟨(draw_ok z (side_le t)).2,arcData z,localData z,fun d x => positions z x d⟩

end VertexDecision.Trace.Build.Atlas
