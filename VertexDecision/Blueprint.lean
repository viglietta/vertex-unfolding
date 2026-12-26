import VertexDecision.ApexGrid

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Filter _root_.Topology

structure Blueprint where
  A : V3
  B : V3
  C : V3
  D : V3
  mixed : Bool
  cuts : Cuts

namespace Blueprint

variable (g : Blueprint) (r : ℝ)

def wDepth := if g.mixed then r else g.cuts.w.val
def zDepth := if g.mixed then r else g.cuts.z.val
def U := mix g.D g.A g.cuts.u.val
def V := mix g.D g.B g.cuts.v.val
def W := mix g.D g.C (g.wDepth r)
def X := mix (g.W r) g.U g.cuts.x.val
def Y := mix (g.W r) g.V g.cuts.y.val
def Z := mix (g.W r) g.C (g.zDepth r)

def raw : Knot → V3
  | .inl 0 => g.A
  | .inl 1 => g.B
  | .inl 2 => g.C
  | .inr 0 => g.X r
  | .inr 1 => g.U
  | .inr 2 => g.Z r
  | .inr 3 => g.V
  | .inr 4 => g.Y r

def clipRate (rates : Rates) (m : Row) (i : Fin 3) :=
  if g.mixed ∧ m = 2 ∧ i = 0 then r else rates m i

def tip (g : Blueprint) (rates : Rates) (depth r : ℝ) : Socket → V3
  | .inl i => g.raw r (.inl i)
  | .inr (m,j) => mix (g.raw r (.inr m)) (g.raw r (ray m j)) (g.clipRate r rates m j * depth)

def stagedCuts (s : Depth) := {g.cuts with
  w := if g.mixed then s else g.cuts.w
  z := if g.mixed then s else g.cuts.z}

def mark (m : Row) := g.raw 0 (.inr m)

def rim (g : Blueprint) (rates : Rates) (depth r : ℝ) (m : Row) (i : Fin 3) :=
  g.tip rates depth r (.inr (m,i))

theorem raw_frame (s : Depth) {f : Patch.Frame} (ha : f.A = g.A) (hb : f.B = g.B)
    (hc : f.C = g.C) (hd : f.D = g.D) (x : Knot) :
    f.raw (g.stagedCuts s) x = g.raw s.val x := by
  have w : (g.stagedCuts s).w.val = g.wDepth s.val := by simp [stagedCuts,wDepth]; split <;> rfl
  have z : (g.stagedCuts s).z.val = g.zDepth s.val := by simp [stagedCuts,zDepth]; split <;> rfl
  have a : f.U (g.stagedCuts s) = g.U := by rw [Frame.U,ha,hd]; rfl
  have b : f.V (g.stagedCuts s) = g.V := by rw [Frame.V,hb,hd]; rfl
  have c : f.W (g.stagedCuts s) = g.W s.val := by rw [Frame.W,w,hc,hd]; rfl
  rcases x with j|m
  · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  rcases (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) m with
    rfl|rfl|rfl|rfl|rfl
  · rw [Frame.raw,Frame.X,a,c];rfl
  · exact a
  · rw [Frame.raw,Frame.Z,c,hc,z];rfl
  · exact b
  · rw [Frame.raw,Frame.Y,b,c];rfl

theorem tip_frame (s : Depth) {f : Patch.Frame} (ha : f.A = g.A) (hb : f.B = g.B)
    (hc : f.C = g.C) (hd : f.D = g.D) (rates : Rates) (depth : ℝ) (x : Socket) :
    f.tip (g.stagedCuts s) (g.clipRate s.val rates) depth x = g.tip rates depth s.val x := by
  rcases x with i|⟨m,j⟩
  · exact g.raw_frame s ha hb hc hd _
  rw [Frame.tip,tip,g.raw_frame s ha hb hc hd,g.raw_frame s ha hb hc hd]

@[simp] theorem rim_zero (rates : Rates) (m : Row) (i : Fin 3) :
    g.rim rates 0 0 m i = g.mark m := by
  simp [rim,tip,mix,mark]

end Blueprint
end VertexDecision.Cap.Patch
