import Complexity.CookLevin
import Complexity.OneHotEmitter
import Complexity.TransitionEmitter

namespace Bridge.Sim
open Complexity SAT CSPSAT ThreeSAT

variable {m d : Nat}

theorem atom_range {i : Nat} (hi : i < m * (d + 1)) :
    ∃ a : Atom m d, atomIndex a = i := by
  have hl : i / (d + 1) < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hi
  refine ⟨(⟨_,hl⟩, ⟨_, Nat.mod_lt i (show 0 < d + 1 by omega)⟩),?_⟩
  change i / (d + 1) * (d + 1) + i % (d + 1) = i
  rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

def Reads (v : Valuation m d) (a : Assignment) :=
  ∀ i j, a (atomIndex (i,j)) = true ↔ v i = j

theorem Reads.agree {v : Valuation m d} {a : Assignment} (h : Reads v a) :
    AgreesBelow (m*(d+1)) a (assignmentOf v) := by
  intro i hi
  obtain ⟨⟨r,j⟩,rfl⟩ := atom_range hi
  exact Bool.eq_iff_iff.mpr ((h r j).trans (assignmentOf_atom v (r,j)).symm)

theorem reads_self (v : Valuation m d) : Reads v (assignmentOf v) :=
  fun i j => assignmentOf_atom v (i,j)

theorem Reads.only {u v : Valuation m d} {a : Assignment} (h : Reads u a) (k : Reads v a) :
    u = v := by
  funext i
  exact (h i (v i)).mp ((k i (v i)).mpr rfl)

theorem read_encode (P : CSPSAT.Instance m d) (a : Assignment) :
    evalCNF a (CSPSAT.encode P) = true ↔ ∃ v, Reads v a ∧ Satisfied v P := by
  constructor
  · intro he
    obtain ⟨h,t⟩ := (encode_correct a P).mp he
    refine ⟨valuationOf a h, fun i j => valuationOf_atom a h (i,j), ?_⟩
    intro row hr
    obtain ⟨atom,ha,hf⟩ := t row hr
    refine ⟨atom,ha,fun e => ?_⟩
    exact Bool.false_ne_true (hf.symm.trans ((valuationOf_atom a h atom).mpr e))
  · rintro ⟨v,h,valid⟩
    have bound : CNFBelow (m*(d+1)) (CSPSAT.encode P) :=
      fun _ hc _ hi => encode_variables_lt P hc hi
    rw [evalCNF_agrees bound h.agree]
    exact valuation_satisfies_encode v P valid

end Bridge.Sim
