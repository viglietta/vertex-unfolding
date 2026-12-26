import Bloom.DigitsCompile

namespace Bloom.Digits.Expr
open Logic (Word Reg encode read Graph)
variable {m : Nat}

abbrev test (p : Expr m) (i j : Fin m) := Digits.test p.cnf i j

theorem target (p : Expr m) (i j : Fin m) (X Y : Reg m) (z : Bool) :
    (∃ a, Logic.ell (p.test i j) ⟨X,Y,a,z⟩ = (p.test i j).T) ↔
      X = encode (read X) ∧ Y = encode (read Y) ∧ eval (read X) (read Y) p = true := by
  rw [←correct]
  exact target_iff p.short X Y

theorem graph (p : Expr m) (i j : Fin m) (s f : Word m)
    (Adj : Word m → Word m → Prop) (exactly : ∀ x y, eval x y p = true ↔ Adj x y)
    (symm : ∀ {x y}, Adj x y → Adj y x) (source : Adj s s) (finish : Adj f f)
    (startBit : s i = true) (endBit : f j = true)
    (uniqueStart : ∀ {x y}, Adj x y → x i = true → x = s)
    (uniqueEnd : ∀ {x y}, Adj x y → y j = true → y = f) :
    Graph (p.test i j) Adj s f := by
  refine ⟨T_pos p.cnf (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt),T_le p.short,
    symm,source,finish,startBit,endBit,uniqueStart,uniqueEnd,?_,?_⟩
  · intro b e
    obtain ⟨x,y,a⟩ := (target_iff p.short b.X b.Y).mp ⟨b.aux,e⟩
    exact ⟨x,y,(exactly _ _).mp ((p.correct _ _).mp a)⟩
  · intro x y adj
    exact (edge_iff p.short x y).mpr ((p.correct x y).mpr ((exactly x y).mpr adj))

theorem bits (p : Expr m) (i j : Fin m) :
    Logic.K (p.test i j) < 2 ^ (4 * (2*m + 5*p.nodes + 1)) ∧
    (p.test i j).T < 2 ^ (4 * (2*m + 5*p.nodes + 1)) ∧
    ∀ l, 0 < (p.test i j).weight l ∧
      (p.test i j).weight l < 2 ^ (4 * (2*m + 5*p.nodes + 1)) := by
  have rows := p.cnf_size
  have le : 2 ^ (4 * (m + (m + p.nodes) + p.cnf.length)) ≤
      2 ^ (4 * (2*m+5*p.nodes+1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have max := Nat.lt_of_lt_of_le (K_bits p.short) le
  exact ⟨max,Nat.lt_of_le_of_lt (T_le p.short) max,
    fun i => ⟨weight_pos _ i,Nat.lt_of_lt_of_le (weight_bits p.short i) le⟩⟩

theorem count (p : Expr m) (i j : Fin m) :
    (p.test i j).as.length ≤ 10*p.nodes + 2 := by
  change (auxiliaries p.nodes p.cnf.length).length ≤ _
  rw [aux_length]
  have := p.cnf_size
  omega

end Bloom.Digits.Expr
