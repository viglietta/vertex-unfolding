import Bloom.TraceLocal

namespace Bloom.Trace
variable {S X : Type}

def Done (entry exit ordinary : X → Prop) (change : X → X → Prop)
    (fee : X → X → Nat) (n : Nat) : Prop :=
  ∃ a b k, entry a ∧ Count (Edit ordinary change) fee a b k ∧ exit b ∧ k ≤ n

def Running (view : S → View X) (side : S → Prop) (entry ordinary : X → Prop)
    (change : X → X → Prop) (fee : X → X → Nat) (x : S) (n : Nat) : Prop :=
  Compute (view x).flag ∧ side x ∧ ordinary (view x).bits ∧
    ∃ a k, entry a ∧ Count (Edit ordinary change) fee a (view x).bits k ∧ k ≤ n

def Progress (view : S → View X) (side : S → Prop) (entry exit ordinary : X → Prop)
    (change : X → X → Prop) (fee : X → X → Nat) (x : S) (n : Nat) : Prop :=
  Prep (view x).flag ∨ Running view side entry ordinary change fee x n ∨
    Done entry exit ordinary change fee n

variable {R : S → S → Prop} {view : S → View X} {side : S → Prop}
    {entry exit ordinary : X → Prop} {change : X → X → Prop} {x y : S}
    {n m : Nat} {fee : X → X → Nat}

theorem Done.more (d : Done entry exit ordinary change fee n) (h : n ≤ m) :
    Done entry exit ordinary change fee m := by
  obtain ⟨a,b,k,start,path,stop,le⟩ := d
  exact ⟨a,b,k,start,path,stop,Nat.le_trans le h⟩

def meter (view : S → View X) (fee : X → X → Nat) (x y : S) :=
  fee (view x).bits (view y).bits

variable (g : Rules R view side entry exit ordinary change)
    (legal : ∀ {a}, entry a → ordinary a) (apart : ∀ {a}, entry a → exit a → False)

include g in
theorem released (e : R x y) (run : Running view side entry ordinary change fee x n)
    (op : Release (view x).flag (view y).flag) : Done entry exit ordinary change fee n := by
  obtain ⟨c,t,o,a,k,en,p,h⟩ := run
  exact ⟨a,_,k,en,p,g.leave e c t o op,h⟩

include g legal apart in
theorem advance (e : R x y) (active : Active (view y).flag)
    (p : Progress view side entry exit ordinary change fee x n) :
    Progress view side entry exit ordinary change fee y (n + meter view fee x y) := by
  rcases p with pre | run | done
  · cases c : (view y).flag .C with
    | false =>
      have v : (view y).flag .V = false := by
        cases eq : (view y).flag .V with
        | false => rfl
        | true => exact (g.barrier e pre ⟨pre.2.2,eq⟩).elim
      exact .inl ⟨active,c,v⟩
    | true =>
      obtain ⟨_,cmp,en,t⟩ := g.start apart e pre (.inl ⟨pre.2.1,c⟩)
      exact .inr (.inl ⟨cmp,t,legal en,_,0,en,.stay _,Nat.zero_le _⟩)
  · by_cases op : Release (view x).flag (view y).flag
    · exact .inr (.inr ((released g e run op).more (Nat.le_add_right ..)))
    obtain ⟨cmp,t,o,a,k,en,path,le⟩ := run
    have v : (view y).flag .V = false := by
      cases eq : (view y).flag .V with
      | false => rfl
      | true => exact (op (.inr (.inr ⟨cmp.2.2.1,eq⟩))).elim
    cases c : (view y).flag .C with
    | false => exact .inl ⟨active,c,v⟩
    | true =>
      have r : (view y).flag .R = false := by
        cases eq : (view y).flag .R with
        | false => rfl
        | true => exact (op (.inr (.inl ⟨cmp.2.2.2.1,eq⟩))).elim
      have next : Compute (view y).flag := ⟨active,c,v,r,g.hold e cmp t o⟩
      refine .inr (.inl ⟨next,g.tip e cmp t o next,?_⟩)
      rcases g.bits e with eq | ⟨_,ch⟩
      · rw [← eq]
        exact ⟨o,a,k,en,path,by omega⟩
      · have o' := g.edit e cmp t o next ch
        have edge : Edit ordinary change (view x).bits (view y).bits := ⟨o,o',ch⟩
        exact ⟨o',a,_,en,path.trans (.single edge),Nat.add_le_add_right le _⟩
  · exact .inr (.inr (done.more (Nat.le_add_right ..)))

end Bloom.Trace
