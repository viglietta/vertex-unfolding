import VertexDecision.UniversalContactPanel

namespace VertexDecision.Universal.Lattice
open Flare Trace

variable {u a b : ℤ} {r s : ℝ} {p q : XY} {x y : V2}

open Ten.Contact (compareCore rear Keeps)
variable {F I : Type} {D : Board F} {B : Block I} {f g : F}
  {v w : XY} {d n : V2} {j t : ℝ}

def Exact (u : ℤ) (qs : List XY) (zs : List V2) :=
  List.Perm (qs.map realPt) (zs.map fun z => unit u • z)

theorem Exact.keeps {i : I} {zs : List V2} (e : Exact u (B.data.corners i) zs)
    (h : Embedded B D f g) : Keeps D (unit u) (h.port i) zs := by
  intro z hz
  have m : unit u • z ∈ (B.data.corners i).map realPt :=
    e.mem_iff.mpr (List.mem_map_of_mem hz)
  obtain ⟨q,hq,r⟩ := List.mem_map.mp m
  exact h.mark hq r

theorem Exact.only {qs : List XY} {zs : List V2} (e : Exact u qs zs) (m : p ∈ qs) :
    ∃ z ∈ zs, At u p z := by
  obtain ⟨z,hz,k⟩ := List.mem_map.mp (e.mem_iff.mp (List.mem_map_of_mem m))
  exact ⟨z,hz,k.symm⟩

private theorem rotate {T : Type} (a b c d : T) : List.Perm [a,b,c,d] [d,a,b,c] :=
  (List.Perm.cons a (List.Perm.cons b (List.Perm.swap _ _ _))).trans
    ((List.Perm.cons a (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))

theorem pair_front (h : At u p x) (q : XY) (k : realPt v = d + j • n)
    (l : realPt w = n) :
    Exact u ((pairBlock u p q v w).data.corners false) (compareCore j 0 x d n) := by
  have a := (tenth_ok u).along v
  have b := (two_ok u).along w
  have c := (arm_ok u).along w
  simp only [Exact,pairBlock,Bool.false_eq_true,ite_false,List.map_cons,List.map_nil,
    (h.sub a).real,(h.add a).real,(h.sub b).real,(h.sub c).real,k,l,compareCore,rear,add_zero]
  exact rotate _ _ _ _

theorem pair_back (h : At u p x) (m : At u q (x-t • n)) (k : realPt v = d + j • n)
    (l : realPt w = n) :
    Exact u ((pairBlock u p q v w).data.corners true) (compareCore j t (x-t • n) (-d) (-n)) := by
  have a := (tenth_ok u).along v
  have b := (two_ok u).along w
  have c := (arm_ok u).along w
  have z : rear (x-t • n) (-n) t = x+(23/8:ℝ) • n := by
    rw [rear,smul_neg,sub_neg_eq_add,add_smul]
    abel
  have e : -d+j • -n = -(d+j • n) := by rw [smul_neg,neg_add]
  simp only [Exact,pairBlock,ite_true,List.map_cons,List.map_nil,
    (m.sub a).real,(m.add a).real,(m.add b).real,(h.add c).real,k,l,compareCore,z,e]
  simp only [smul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  exact (rotate _ _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))

open Ten.Contact (transverseAxis panel_line)

theorem incline_bound (i : Fin 8) (t : Build.Test) : |Ten.Contact.incline i t| ≤ 1 := by
  cases t <;> unfold Ten.Contact.incline <;> split_ifs <;> norm_num [Build.Test.skew]

theorem panel_exact (hu : 0 < u) (z : Slot) (i : Fin 8) (t : Build.Test) :
    let h := t.rise (rate u^4)
    let P := Trace.focus z i
    let U := transverseAxis z i
    let V := inward z i
    let j : ℝ := Ten.Contact.incline i t
    Exact u ((panel u z i t).data.corners false) (compareCore j 0 P U V) ∧
    Exact u ((panel u z i t).data.corners true) (compareCore j h (P-h • V) (-U) (-V)) := by
  have h := testAt_ok hu z i (side z i) t
  rw [side_ok] at h
  exact ⟨pair_front (focus_ok u z i) _ (panel_line z i t) (side_ok z i),
    pair_back (focus_ok u z i) h (panel_line z i t) (side_ok z i)⟩

end VertexDecision.Universal.Lattice

