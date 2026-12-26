import Bloom.TraceOrder

namespace Bloom.Trace
variable {S X : Type} {R : S → S → Prop} {w : S → S → Nat}
    {x y : S} {n : Nat}

structure View (X : Type) where
  flag : Settings
  bits : X

def restrict (R : S → S → Prop) (p : S → Prop) (x y : S) :=
  R x y ∧ p x ∧ p y

theorem first_change (f : S → Bool) (p : Count R w x y n)
    (hx : f x = true) (hy : f y = false) :
    ∃ a b k, Count (restrict R (fun z => f z = true)) w x a k ∧
      R a b ∧ f a = true ∧ f b = false ∧ k + w a b ≤ n := by
  induction p with
  | stay => simp [hx] at hy
  | @step a b c l e _ ih =>
    cases h : f b with
    | false => exact ⟨a,b,0,.stay _,e,hx,h,by omega⟩
    | true =>
      obtain ⟨u,v,k,left,edge,au,nv,le⟩ := ih h hy
      exact ⟨u,v,_,.step ⟨e,hx,h⟩ left,edge,au,nv,by omega⟩

private theorem suffix (f : S → Bool) (p : Count R w x y n) (hy : f y = true) :
    (f x = true ∧ Count (restrict R (fun z => f z = true)) w x y n) ∨
    ∃ a b k, R a b ∧ f a = false ∧ f b = true ∧
      Count (restrict R (fun z => f z = true)) w b y k ∧ k ≤ n := by
  induction p with
  | stay => exact .inl ⟨hy,.stay _⟩
  | @step a b c l e _ ih =>
    rcases ih hy with ⟨hb,q⟩ | ⟨u,v,k,edge,hu,hv,q,le⟩
    · cases ha : f a with
      | false => exact .inr ⟨a,b,_,e,ha,hb,q,by omega⟩
      | true => exact .inl ⟨rfl,.step ⟨e,ha,hb⟩ q⟩
    · exact .inr ⟨u,v,k,edge,hu,hv,q,by omega⟩

def Active (s : Settings) : Prop :=
  admissible s = true ∧ s .B = true

variable {view : S → View X}

theorem last_B (rows : ∀ {a b}, R a b → Permitted (view a).flag (view b).flag)
    (p : Count R w x y n)
    (hx : admissible (view x).flag = true) (xb : (view x).flag .B = false)
    (hy : admissible (view y).flag = false) :
    ∃ a b c d k, R a b ∧ Opens (view a).flag (view b).flag .B ∧
      admissible (view a).flag = true ∧ (view a).flag .P = false ∧
      (view a).flag .C = false ∧ Active (view b).flag ∧ (view b).flag .C = false ∧
      Count (restrict R (fun z => Active (view z).flag)) w b c k ∧
      R c d ∧ Opens (view c).flag (view d).flag .P ∧ k + w c d ≤ n := by
  obtain ⟨c,d,l,pre,e,ac,nd,le⟩ := first_change (fun s => admissible (view s).flag) p hx hy
  obtain ⟨pOpen,bUp,_,_⟩ := first_exit (rows e) ac nd
  rcases suffix (fun s => (view s).flag .B) pre bUp with
    ⟨up,_⟩ | ⟨a,b,k,⟨turn,aa,ab⟩,closed,up,tail,lim⟩
  · simp [xb] at up
  have ok := rows turn
  have changed : (view b).flag = toggle (view a).flag .B :=
    (single ok (h:=.B) (by simp [closed,up])).2
  have folded : (view a).flag .P = false := by
    have h := (locked ab up).2.2
    simpa [changed,toggle] using h
  have before := (opening_B ok aa ⟨closed,up⟩ folded).2.2
  have after : (view b).flag .C = false := by simp [changed,toggle,before]
  exact ⟨a,b,c,d,k,turn,⟨closed,up⟩,aa,folded,before,⟨ab,up⟩,after,
    tail.lift (fun ⟨⟨move,u,v⟩,i,j⟩ => ⟨move,⟨u,i⟩,⟨v,j⟩⟩),e,pOpen,by omega⟩

end Bloom.Trace
