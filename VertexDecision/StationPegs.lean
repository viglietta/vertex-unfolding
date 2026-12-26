import VertexDecision.NearSides

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate

variable {s : ℝ} {f : Front} {o : Bool}

theorem station_short_peg (h : Tiny s) (o : Bool) (ok : f.admissible) :
    Tight s (Lock.Plate.corners (station s o f)) (short s) := by
  have u : Short 11 (short s) (R s) := by
    obtain ⟨p,q⟩ := chain_dir h.1 h.sm
    simp only [Short,sq2,dot2,Prod.fst_sub,Prod.snd_sub,R,Lock.rightEnd,short]
    nlinarith [mul_lt_mul_of_pos_left q (by linarith : 0 < slope s)]
  refine ⟨shortBack s,bend s (short s) (R s) (delta s),?_,(shoulder_short h.1 h.sm).2,
    (joint_short h.1 h.sm u).1⟩
  obtain ⟨pre,eq⟩ : ∃ pre, rear s (attached o) = pre ++ [shortBack s,short s] := by
    cases o
    · exact ⟨[untagged s,0],rfl⟩
    · exact ⟨[long s,longBack s,0],rfl⟩
  apply Adjacent.of_list (station_strict h.1 h.sm o ok)
    ([L s] ++ before s (L s) (lead s o) o ++ pre) (R s :: front s f)
  simp only [station,eq,L,R,List.append_assoc,List.cons_append,List.nil_append,after,ite_true,delta]

theorem station_long_peg (h : Tiny s) (ok : f.admissible) :
    Tight s (Lock.Plate.corners (station s true f)) (long s) := by
  have u : Short 11 (L s) (long s) := by
    obtain ⟨p,q⟩ := chain_dir h.1 h.sm
    obtain ⟨_,_,_,_,k,m,_⟩ := grade_range h.1 h.sm
    simp only [Short,sq2,dot2,Prod.fst_sub,Prod.snd_sub,L,Lock.leftEnd,long]
    have z : |5*s/4+eta s-(5*s/4+slope s/2)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h.sm]
    linarith [sq_le_sq.mpr (z.trans (le_abs_self _))]
  refine ⟨bend s (L s) (long s) (1-delta s),longBack s,?_,
    (joint_short h.1 h.sm u).2,(shoulder_short h.1 h.sm).1⟩
  apply Adjacent.of_list (station_strict h.1 h.sm true ok) [L s]
    (0::shortBack s::short s::bend s (short s) (R s) (delta s)::R s::front s f)
  rfl

theorem station_pegs (h : Tiny s) (ok : f.admissible) (w : Pole) (z : Bool)
    (req : (Descriptor.station o f).required (peg w (some z)) = true) :
    Tight s (Lock.Plate.corners (station s o f))
      ((Descriptor.station o f).atFlag s (peg w (some z))) := by
  cases w <;> cases z <;> try contradiction
  · exact station_short_peg h o ok
  · cases o
    · contradiction
    · exact station_long_peg h ok

end VertexDecision.Trace.Build
