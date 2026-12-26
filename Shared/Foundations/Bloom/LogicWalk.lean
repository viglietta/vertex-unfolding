import Bloom.LogicRoute

namespace Bloom.Logic
variable {m : Nat} {A : Type} {t : Test m A}
  {Adj : Word m → Word m → Prop} {s f x y : Word m}

theorem prepared (g : Graph t Adj s f) {z : Bool} (edge : Adj x y) :
    ∃ a, Ordinary t (put z x y a) ∧ Ordinary t (put (!z) y x a) := by
  cases z
  · obtain ⟨a,eq⟩ := g.witness edge
    refine ⟨a,(valid_put g.bounds ..).mpr ?_,(valid_put g.bounds ..).mpr ?_⟩
    · exact Nat.le_of_eq eq
    · exact Nat.le_of_eq eq.symm
  · obtain ⟨a,eq⟩ := g.witness (g.symm edge)
    refine ⟨a,(valid_put g.bounds ..).mpr ?_,(valid_put g.bounds ..).mpr ?_⟩
    · exact Nat.le_of_eq eq.symm
    · exact Nat.le_of_eq eq

theorem along (g : Graph t Adj s f) {z : Bool} {w : Word m} {a : A → Bool}
    (ok : Ordinary t (put z x w a)) (edge : Adj x y) :
    ∃ c, Ordinary t (put (!z) y x c) ∧
      Count (Edit t) toll (put z x w a) (put (!z) y x c) 1 := by
  obtain ⟨c,u,v⟩ := prepared (z := z) g edge
  have same := within_mode g.bounds ok u
  have toggle : Edit t (put z x y c) (put (!z) y x c) :=
    ⟨u,v,.inr (.inr (.inr (by cases z <;> exact ⟨by simp [put],rfl,rfl,rfl⟩)) )⟩
  have e := same.trans (Count.single (w := toll) toggle)
  exact ⟨c,v,by cases z <;> exact e⟩

def pad (z : Bool) (n : Nat) : Nat := if n % 2 = z.toNat then 1 else 0

theorem route (g : Graph t Adj s f) {z : Bool} {w : Word m} {a d : A → Bool}
    (ok : Ordinary t (put z x w a)) (dest : Ordinary t (put true f f d))
    {n : Nat} (p : Count Adj (fun _ _ => 1) x f n) :
    Count (Edit t) toll (put z x w a) (put true f f d) (n + pad z n) := by
  induction p generalizing z w a with
  | stay =>
    cases z
    · obtain ⟨_,v,q⟩ := along g ok g.finish
      exact q.trans (within_mode g.bounds v dest)
    · exact within_mode g.bounds ok dest
  | @step x y f n edge _ ih =>
    obtain ⟨c,v,q⟩ := along g ok edge
    have eq : 1+n+pad z (1+n) = 1+(n+pad (!z) n) := by
      cases z <;> simp [pad] <;> grind
    rw [eq]
    exact q.trans (ih g v dest)

theorem lift_count (g : Graph t Adj s f) {n : Nat} (p : Count Adj (fun _ _ => 1) s f n) :
    ∃ b c, Entry t b ∧ Count (Edit t) toll b c (n + pad false n) ∧ Exit t c := by
  obtain ⟨a,ea⟩ := g.witness g.source
  obtain ⟨d,ed⟩ := g.witness g.finish
  have start : Entry t (put false s s a) :=
    (entry_iff g.bounds _).mpr ⟨rfl,imb_encode _,imb_encode _,ea,by simp [put,encode,g.startBit]⟩
  have fin : Exit t (put true f f d) :=
    (exit_iff g.bounds _).mpr ⟨rfl,imb_encode _,imb_encode _,ed,by simp [put,encode,g.endBit]⟩
  exact ⟨_,_,start,route g (entry_ordinary start) (exit_ordinary fin) p,fin⟩

theorem walk_iff_edits (g : Graph t Adj s f) :
    Walk Adj s f ↔ ∃ b c, Entry t b ∧ Walk (Edit t) b c ∧ Exit t c := by
  constructor
  · intro w
    obtain ⟨n,p⟩ := w.count (fun _ _ => 1)
    obtain ⟨b,c,h,r,q⟩ := lift_count g p
    exact ⟨b,c,h,r.walk,q⟩
  · rintro ⟨b,c,h,r,q⟩
    obtain ⟨n,p⟩ := r.count toll
    exact (project_count g h p q).walk

end Bloom.Logic
