import VertexDecision.TrialSeam
import VertexDecision.ScheduleCost

namespace VertexDecision.DiskSection.Alg.Frame
open Flare Flare.Sections DiskArms DiskMap
variable {I : Type} {w : I → V3 → Prop} {rows : Rows}
    {z : Frame} {c : Chart}

def panelEval (z : Frame) (j : Fin 4) (k : Fin 29) (T : ℚ) (i : Index) :=
  let A := z.panel j i z.t
  let B := z.panel j (next i) z.t
  orient A B (z.top j k T) + orient A B (z.origin i)/Q.read z.t * (Q.read T-Q.read z.t)

def tipOk (z : Frame) (j : Fin 4) (T : ℚ) (k : Fin 29) :=
  (List.finRange 28).all (fun i => (z.panelEval j k T i).nz)

def tipIdx (z : Frame) (j : Fin 4) (T : ℚ) := first (z.tipOk j T)

def draw (z : Frame) (rows : Rows) (T : ℚ) (i : Option Index) : P :=
  let j := z.seam rows
  match i with
  | some u => output (z.panel j u z.t)
  | none => output (z.top j (z.tipIdx j T) T)

theorem Matches.panelEval (a : z.Matches c) (j : Fin 4) (k : Fin 29) (T : ℚ) (i : Index) :
    let d := c.vary (c.trial z.q j)
    (z.panelEval j k T i).real = (d.panelPlane z.t i).atPt (d.candidate z.q T k) := by
  let d := c.vary (c.trial z.q j)
  have f : real (z.origin i) = d.foot i := a.origin i
  simp only [Frame.panelEval,Q.add,Q.sub,Q.div,Q.mul,Q.reading,orient_real,a.panel,a.top,f,d,
    Chart.panelPlane,Chart.tiltForm,Chart.combine_eval,Chart.candidate_level,Chart.level_foot,
    sub_zero,Chart.through_eval,Plane.det,Chart.project,Separation.orient,
    Prod.fst_sub,Prod.snd_sub]
  ring

theorem Matches.tip_iff (a : z.Matches c) (j : Fin 4) (k : Fin 29) (T : ℚ) :
    let d := c.vary (c.trial z.q j)
    z.tipOk j T k = true ↔ d.Avoids z.t (d.candidate z.q T k) := by
  simp only [tipOk,List.all_eq_true,List.mem_finRange,true_implies,Q.nz_iff,a.panelEval,
    Chart.Avoids]

theorem Matches.tip_valid (a : z.Matches c) (j : Fin 4) {T : ℚ}
    (pos : 0 < (z.t:ℝ)) (high : (z.t:ℝ) < T) :
    let d := c.vary (c.trial z.q j)
    d.Avoids z.t (d.candidate z.q T (z.tipIdx j T)) := by
  obtain ⟨k,e⟩ := (c.vary (c.trial z.q j)).grid_avoids pos high
    (show 0 < (z.q:ℝ) by linarith only [a.valid.many])
  exact (a.tip_iff j _ T).mp (hit _ ⟨k,(a.tip_iff j k T).mpr e⟩)

theorem drawn {g : V2} (r : Ready z.m z.q z.rim g) (big : 10000 ≤ (z.m:ℝ))
    (many : 1 ≤ (z.q:ℝ)) (bound : |z.mid| ≤ 1/2) (edge : Border w z) (rep : Covers rows w)
    {T : ℚ} (pos : 0 < (z.t:ℝ)) (high : (z.t:ℝ) < T) :
    ∃ d : Chart, Placed z.m z.q w z.rim z.rank z.order d ∧
      d.drift = center z.q z.rank+(z.seam rows).val/(60*(z.q:ℝ)) ∧
      (∀ i, embed (z.draw rows T (some i)) = d.point z.t i) ∧
      d.Avoids z.t (d.candidate z.q T (z.tipIdx (z.seam rows) T)) ∧
      embed (z.draw rows T none) = d.candidate z.q T (z.tipIdx (z.seam rows) T) := by
  obtain ⟨c,a⟩ := match_exists r big many bound
  exact ⟨_,a.placed edge rep (a.drift.symm ▸ bound),
    congrArg (fun x : ℝ => x+(z.seam rows).val/(60*(z.q:ℝ))) a.drift,
    fun i => a.panel _ i _,a.tip_valid _ pos high,a.top _ _ _⟩

end VertexDecision.DiskSection.Alg.Frame
