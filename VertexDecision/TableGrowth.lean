import VertexDecision.TableBudget

namespace VertexDecision.Table
open Cap.Pins

theorem cost_growth {s n b N B : ℕ} (h : 1 ≤ s) (x : Growth s n N 2) (y : Growth s b B 44) :
    Growth s (costBound n b) (costBound N B) 46 := by
  let c := Growth.constant s
  have u := x.mul ((c 3).mul (y.add (c 3) h))
  have v := x.mul (((c 18).mul (x.add (c 1) h)).add (c 1) h)
  exact ((x.add u h).add v h).add (c 1) h

def upperSteps (s : ℕ) := s + 2 * Emitter.operations s s
def upperLength (s : ℕ) := labels s s + (s+3)*Emitter.operations s s + 1

theorem rate {s : ℕ} (h : 1 ≤ s) :
    Growth s (upperSteps s) (upperSteps 1) 4 ∧
    Growth s (upperLength s) (upperLength 1) 5 := by
  let c := Growth.constant s
  have x := Growth.linear s
  have u := x.pow 2
  have a := (((c 142).mul u).add ((c 6).mul x) h).add (c 19) h
  have b := (((c 35).mul u).add ((c 154).mul x) h).add (c 78) h
  have z := ((a.add (b.mul x) h).mul x).add (c 3) h
  have l := (x.mul (x.mul (c 2))).add (x.add (x.mul (x.mul (c 3))) h) h
  exact ⟨x.add ((c 2).mul z) h,(l.add ((x.add (c 3) h).mul z) h).add (c 1) h⟩

theorem membership {a : Table} (h : a.valid) :
    let s := a.size
    a.formula.quadratic (s+1) ∧ a.work ≤ upperSteps 1*s^4 ∧
    inputLength a.formula ≤ upperLength 1*s^5 ∧
    (a.unfolds ↔ ∃ w, a.formula.eval w) := by
  obtain ⟨q,t,l,e⟩ := upper h
  have g := rate (s := a.size) (by unfold size; omega)
  exact ⟨q,t.trans g.1,l.trans g.2,e⟩

theorem restricted.valid {a : Table} (h : a.restricted) : a.valid := by
  obtain ⟨P,p,r⟩ := h
  exact ⟨P,p,r.1⟩

end VertexDecision.Table
