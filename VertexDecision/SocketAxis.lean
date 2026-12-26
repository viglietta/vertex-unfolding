import VertexDecision.LargeAxis
import VertexDecision.PlankAxis
import VertexDecision.HatAxis
import VertexDecision.Zone

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate

variable {s : ℝ} {d : Descriptor} {f : Front}

def inward : Pole → V2
  | .bottom => upward
  | .right => (-(2/5),0)
  | .top => (0,-(2/5))
  | .left => (2/5,0)

theorem tile_side (h : Tiny s) (a b c d : Label) (w : Pole) :
    Leads (inward w) (quarter w 0) (Lock.Plate.corners (ordinary s a b c d)) := by
  intro x e n
  obtain ⟨y,rfl⟩ := (quarter_inv w).2 x
  have t := Lock.Plate.inside h.1 h.sm e
  have p : y ≠ 0 := fun r => n (congrArg (quarter w) r)
  have u : 0 < y.2 := by
    have use {k : Label} (m : InnerSide k y) : 0 < y.2 := m.resolve_right (fun g => p g.1)
    cases w <;> simp only [quarter,Function.comp_apply,id_eq,Lock.Plate.Inside,Lock.Plate.fourth] at t
    · exact use t.2.2.1
    · exact use t.1
    · exact use t.2.2.2
    · exact use t.2.1
  cases w <;> simp [inward,quarter,turn,upward,dot2] <;> linarith

theorem station_bottom (h : Tiny s) (o : Bool) (ok : f.admissible) :
    Leads upward 0 (Lock.Plate.corners (station s o f)) := by
  intro x e n
  have m := ((station_zone h.1 h.sm ok e).resolve_left n).2.1
  simp [upward,dot2]
  linarith

theorem station_top (h : Tiny s) (o : Bool) (ok : f.admissible)
    (g : (Descriptor.station o f).tip = true) :
    Leads (-upward) ((Descriptor.station o f).apex s) (Lock.Plate.corners (station s o f)) := by
  intro x e n
  have u := (station_crown h o ok g).2 _ e n
  simp only [dot2,upward,Prod.fst_neg,Prod.snd_neg]
  linarith

theorem Descriptor.unrooted (h : Tiny s) (q : ScalarQ s) (ok : d.admissible) :
    ∃ u, d.fits s u := by
  cases d with
  | tile a b c d =>
    exact ⟨upward,tile_fit (a := a) (b := b) (c := c) (d := d) h ok
      (by unfold upward; scalar_closure) (by norm_num [upward,dot2,sq2])⟩
  | station o f => exact ⟨_,station_fit (f := f) h o ok⟩
  | link => exact ⟨_,fit_link h q⟩
  | plank l => exact ⟨_,plank_fit h q l⟩
  | pendant => exact ⟨_,hat_fit h⟩

theorem Descriptor.atSocket (h : Tiny s) (q : ScalarQ s) (ok : d.admissible)
    (w : Socket) (e : d.occupied w = true) :
    ∃ u, d.fits s u ∧ Leads u (d.atFlag s w.flag) (d.cornerSet s) := by
  cases d with
  | tile a b c d =>
    cases w with
    | face p =>
      refine ⟨inward p,tile_fit h ok ?_ ?_,tile_side h a b c d p⟩
      · cases p <;> simp only [inward,upward] <;> scalar_closure
      · cases p <;> norm_num [inward,upward,dot2,sq2]
    | _ => contradiction
  | station o f =>
    have a := station_fit (f := f) h o ok
    cases w with
    | face p =>
      cases p <;> first | contradiction | exact ⟨_,a,station_bottom (f := f) h o ok⟩
    | tip => exact ⟨_,fits_flip a,station_top (f := f) h o ok e⟩
    | tail => contradiction
  | link =>
    cases w with
    | face p => cases p <;> contradiction
    | tip => exact ⟨_,fit_link h q,(ends_link h).1⟩
    | tail => exact ⟨_,fits_flip (fit_link h q),(ends_link h).2⟩
  | plank l =>
    cases w with
    | face p => cases p <;> contradiction
    | tip => exact ⟨_,plank_fit h q l,(ends_plank h l).1⟩
    | tail => exact ⟨_,fits_flip (plank_fit h q l),(ends_plank h l).2⟩
  | pendant =>
    cases w with
    | face p => cases p <;> contradiction
    | tip => exact ⟨_,hat_fit h,hat_leads h⟩
    | tail => contradiction

end VertexDecision.Trace.Build
