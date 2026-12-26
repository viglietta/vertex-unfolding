import VertexDecision.OpenFabricate
import VertexDecision.Decision

noncomputable section
namespace VertexDecision.Trace.Build
open RealSystem Cap Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 550000

variable {V : Type} [Fintype V] [Enumeration V]

theorem Ready.opens {d : Constants} (ok : Ready d) (t : ETR.Formula V) :
    (∃ x, t.eval x) ↔ (run d t).1.hasNoncrossing := by
  have h := assembled_ok (flagId _) (armId _) (ok t) (count_by_length t)
  dsimp only [run]
  rw [(front_ok t d).1,h.1]
  exact fabricate_opens (flagId _) (armId _) (ok t) (count_by_length t)

end VertexDecision.Trace.Build

namespace VertexDecision.Binary
open Trace.Build
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 220000
set_option Elab.async false

def hasNoncrossing (x : Word) := ∃ a : Table, table a = x ∧ a.hasNoncrossing

theorem table_opens (a : Table) : hasNoncrossing (table a) ↔ a.hasNoncrossing := by
  constructor
  · rintro ⟨b,e,h⟩
    have z := congrArg surface e
    rw [surface_ok,surface_ok] at z
    exact z ▸ h
  · exact fun h => ⟨a,rfl,h⟩

theorem hasNoncrossing.unfolds {x : Word} (h : hasNoncrossing x) : unfolds x := by
  obtain ⟨a,rfl,m⟩ := h
  exact ⟨a,rfl,m.unfolds⟩

theorem hasNoncrossing.valid {x : Word} (h : hasNoncrossing x) : valid x := by
  obtain ⟨a,rfl,m⟩ := h
  exact ⟨a,rfl,m.valid⟩

theorem lower_opens {d : Constants} (r : Ready d) (x : Word) :
    sat x ↔ hasNoncrossing (lower d x) := by
  rw [lower,table_opens,sat_iff]
  exact r.opens _

theorem translate_opens {a : Atlas.Data} (h : a.Agrees) {d : Constants} (r : Ready d)
    (x : Word) : sat x ↔ hasNoncrossing (translate h d x).1 := by
  rw [translate_eq]
  exact lower_opens r x

theorem noncrossing_bounds {a : Atlas.Data} (h : a.Agrees) {d : Constants} (r : Ready d)
    (x : Word) :
    Bounds d x (translate h d x) ∧ (sat x ↔ hasNoncrossing (translate h d x).1) :=
  ⟨bounds h r x,translate_opens h r x⟩

theorem noncrossing_hardness :
    ∃ (a : Atlas.Data) (h : a.Agrees) (d : Constants), ∀ x,
    Bounds d x (translate h d x) ∧ (sat x ↔ hasNoncrossing (translate h d x).1) := by
  obtain ⟨d,r⟩ := ready
  exact ⟨Atlas.full,Atlas.full_agrees,d,noncrossing_bounds Atlas.full_agrees r⟩

end VertexDecision.Binary
