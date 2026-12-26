import VertexDecision.TipEdges

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Plane Separation DiskSection Branches

def choicePort (pick : Bool) (m : Row) (right which : Bool) : Socket :=
  if m = 1 ∧ right = false then .inl (if pick then 1 else 0) else port m right which

theorem choicePort_original : ∀ m r w, choicePort false m r w = port m r w := by decide

theorem choicePort_other {m : Row} (h : m ≠ 1) (pick r w : Bool) :
    choicePort pick m r w = port m r w := by simp [choicePort,h]

theorem choicePort_right (pick : Bool) (m : Row) (w : Bool) :
    choicePort pick m true w = port m true w := by simp [choicePort]

theorem choicePort_mem : ∀ p m r w, choicePort p m r w ∈ cycle m := by decide

theorem choicePort_ne : ∀ p m w v, choicePort p m false w ≠ choicePort p m true v := by decide

variable {v : Socket → V3} {ε : ℝ}

theorem Parallel.carries_one (k : Parallel v ε) (b : Certified v) (p : 0 < ε) (pick : Bool) :
    CopyAt ε (cells v 1) (v (.inl (if pick then 1 else 0))) (v (port 1 true false)) := by
  cases pick <;> exact b.copy p (by decide) (by decide) (by decide) (by decide) k.second

theorem Parallel.carries_choice (k : Parallel v ε) (b : Certified v) (p : 0 < ε)
    (h : Carries v ε 2) (m : Row) :
    ∃ a c, ∀ pick, CopyAt ε (cells v m) (v (choicePort pick m false a))
      (v (choicePort pick m true c)) := by
  by_cases one : m = 1
  · subst m
    exact ⟨false,false,k.carries_one b p⟩
  obtain ⟨a,c,u⟩ := k.carries b p h m
  refine ⟨a,c,fun pick => ?_⟩
  rw [choicePort_other one,choicePort_right]
  exact u

theorem Frame.rows_choice (f : Frame) (t : Cuts) (r : Rates) (d : ℝ)
    (s : Frame.Short r d) (b : Certified (f.tip t r d)) (p : 0 < ε)
    (k : Parallel (f.tip t r d) ε) :
    ∃ which : Row → Bool → Bool, ∀ pick m, CopyAt ε (cells (f.tip t r d) m)
      (f.tip t r d (choicePort pick m false (which m false)))
      (f.tip t r d (choicePort pick m true (which m true))) := by
  have all := k.carries_choice b p ⟨false,false,f.exact_row t r d s b p.le⟩
  choose a c h using all
  exact ⟨fun m i => if i then c m else a m,fun pick m => h m pick⟩

end VertexDecision.Cap.Patch
