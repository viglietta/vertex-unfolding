import VertexDecision.TableGrowth
import VertexDecision.TimedReduction

noncomputable section
namespace VertexDecision
open Cap Trace.Build RealSystem

def countBase := 849289 * area 1
def bitsBase (d : Constants) := Pins.finalBits d.bits 1 * area 1^22
def timeBase (d : Constants) := Trace.Build.cost d 1 * area 1^22
def fileBase (d : Constants) := Table.costBound countBase (bitsBase d)

def Reduces (d : Constants) :=
  ∀ {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V),
    let s := inputLength t
    let z := Trace.Build.run d t
    z.1.restricted ∧
    ((∃ x, t.eval x) ↔ z.1.unfolds) ∧
    z.1.rows.length + z.1.coordinates.length ≤ countBase*s^2 ∧
    z.1.Describes (∃ x,t.eval x) (bitsBase d*s^44) ∧
    z.1.size ≤ fileBase d*s^46 ∧ z.2 ≤ timeBase d*s^44

theorem sizes_of_small {a : Table} {s : ℕ} (p : 1 ≤ s) (h : a.Small (area s)) :
    a.rows.length + a.coordinates.length ≤ countBase*s^2 := by
  have x : a.rows.length+a.coordinates.length ≤ 849289*area s := by
    unfold Table.Small at h
    omega
  exact x.trans ((Nat.mul_le_mul_left 849289 (area_growth p)).trans (Nat.mul_assoc _ _ _).symm.le)

theorem Table.Describes.weaken {a : Table} {task : Prop} {k l : ℕ} (h : a.Describes task k)
    (e : k ≤ l) : a.Describes task l := by
  obtain ⟨P,r,c,u,v⟩ := h
  exact ⟨P,r,c.mono e,u,v⟩

theorem combine {task : Prop} {z : Table × ℕ} (d : Constants) (s : ℕ) (p : 1 ≤ s)
    (h : z.1.Describes task (Pins.finalBits d.bits (area s)))
    (f : z.1.Small (area s)) (t : z.2 ≤ Trace.Build.cost d (area s)) :
    z.1.restricted ∧ (task ↔ z.1.unfolds) ∧
    z.1.rows.length + z.1.coordinates.length ≤ countBase*s^2 ∧
    z.1.Describes task (bitsBase d*s^44) ∧
    z.1.size ≤ fileBase d*s^46 ∧ z.2 ≤ timeBase d*s^44 := by
  have x := sizes_of_small p f
  have y : Pins.Growth s (Pins.finalBits d.bits (area s)) (bitsBase d) 44 :=
    bits_growth d.bits p
  obtain ⟨r,j⟩ := h.budget (n:=z.1.rows.length+z.1.coordinates.length) le_rfl
  have b := Table.cost_growth p (n:=z.1.rows.length+z.1.coordinates.length)
    (N:=countBase) (B:=bitsBase d) x y
  exact ⟨r,h.iff,x,h.weaken y,j.trans b,t.trans (Trace.Build.cost_growth d p)⟩

theorem reduction : ∃ d, Reduces d := by
  obtain ⟨d,ok⟩ := timed_exists
  refine ⟨d,?_⟩
  intro V _ _ t s z
  exact combine d s (Nat.succ_pos _) (ok t).1 (ok t).2.1 (ok t).2.2

end VertexDecision
