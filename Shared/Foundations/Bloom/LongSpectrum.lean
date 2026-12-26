import Bloom.Logic

namespace Bloom.Logic
variable {m : Nat} {A : Type} {t : Test m A}
  {Adj : Word m → Word m → Prop} {s f : Word m} {n : Nat}

def FeasibleCount (t : Test m A) (n : Nat) :=
  ∃ b c, Entry t b ∧ Count (Edit t) toll b c n ∧ Exit t c

theorem parity {b c : State m A} (p : Count (Edit t) toll b c n) :
    (b.z.toNat + n) % 2 = c.z.toNat := by
  induction p with
  | stay a => cases a.z <;> rfl
  | @step a d e k _ _ ih =>
    cases h : a.z <;> cases j : d.z <;> simp [toll,h,j] at ih ⊢ <;> omega

theorem feasible_iff (g : Graph t Adj s f) :
    FeasibleCount t n ↔ Count Adj (fun _ _ => 1) s f n ∧ n % 2 = 1 := by
  constructor
  · rintro ⟨b,c,h,p,q⟩
    refine ⟨project_count g h p q,?_⟩
    have r := parity p
    rwa [((entry_iff g.bounds b).mp h).1,((exit_iff g.bounds c).mp q).1,
      Bool.toNat_false,Bool.toNat_true,Nat.zero_add] at r
  · rintro ⟨p,r⟩
    simpa [FeasibleCount,pad,r] using lift_count g p

def upward (a b : State m A) := if !a.z && b.z then 1 else 0
def downward (a b : State m A) := if a.z && !b.z then 1 else 0

theorem split_count {b c : State m A} (p : Count (Edit t) toll b c n) :
    ∃ u d, Count (Edit t) upward b c u ∧ Count (Edit t) downward b c d ∧
      n = u + d ∧ b.z.toNat + u = c.z.toNat + d := by
  induction p with
  | stay => exact ⟨_,_,.stay _,.stay _,rfl,rfl⟩
  | @step a y c k e _ ih =>
    obtain ⟨u,d,up,down,h,f⟩ := ih
    refine ⟨_,_,.step e up,.step e down,?_⟩
    cases x : a.z <;> cases z : y.z <;>
      simp [upward,downward,toll,x,z] at f ⊢ <;> omega

theorem directional {b c : State m A} (h : Bounds t) (e : Entry t b)
    (p : Count (Edit t) toll b c n) (f : Exit t c) :
    Count (Edit t) upward b c (n/2+1) ∧ Count (Edit t) downward b c (n/2) := by
  obtain ⟨u,d,up,down,l,r⟩ := split_count p
  rw [((entry_iff h b).mp e).1,((exit_iff h c).mp f).1,Bool.toNat_true,Bool.toNat_false] at r
  rw [show n/2 = d by omega, show d+1 = u by omega]
  exact ⟨up,down⟩

end Bloom.Logic
