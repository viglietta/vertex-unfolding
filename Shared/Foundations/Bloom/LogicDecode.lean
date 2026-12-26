import Bloom.LogicRead
import Bloom.TraceCount

namespace Bloom.Logic
variable {m : Nat} {A : Type} {t : Test m A} {b c : State m A}
    {Adj : Word m → Word m → Prop} {s f : Word m}

@[simp] theorem read_encode (x : Word m) : read (encode x) = x := by
  funext i
  simp [read,encode]

private def value (r : Reg m) (i : Fin m) :=
  bit (r (i,true)) + bit (r (i,false)) - 1

private theorem oneSum (w : Fin m → Int) (i : Fin m)
    (zero : ∀ j, j ≠ i → w j = 0) : ((List.finRange m).map w).sum = w i := by
  suffices ∀ xs : List (Fin m), xs.Nodup → (xs.map w).sum = if i ∈ xs then w i else 0 by
    simpa using this _ (List.nodup_finRange m)
  intro xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    intro nd
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih tail]
    by_cases eq : j = i
    · subst j; simp [fresh]
    · simp [zero j eq,Ne.symm eq]

@[simp] theorem imb_encode (x : Word m) : imb (encode x) = 0 := by
  have zero (i : Fin m) : value (encode x) i = 0 := by
    cases h : x i <;> simp [value,encode,bit,h]
  change ((List.finRange m).map (value (encode x))).sum = 0
  induction List.finRange m with
  | nil => rfl
  | cons i xs ih => simp [ih,zero]

theorem intermediate (x : Word m) (i : Fin m) (z : Bool) :
    imb (m := m) (fun p => if p.1 = i then z else encode x p) = 2*bit z - 1 := by
  let r : Reg m := fun p => if p.1 = i then z else encode x p
  have zero (j : Fin m) (ne : j ≠ i) : value r j = 0 := by
    cases e : x j <;> simp [value,r,encode,ne,bit,e]
  exact (oneSum (value r) i zero).trans (by simp [value,r]; omega)

private theorem flip_imb {X Y : Reg m} (e : Flip X Y) : imb X ≠ imb Y := by
  obtain ⟨⟨i,a⟩,ne,same⟩ := e
  let w := fun j => value X j - value Y j
  have eq (xs : List (Fin m)) :
      (xs.map (value X)).sum - (xs.map (value Y)).sum = (xs.map w).sum := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons]
      unfold w at *; omega
  have zero (j : Fin m) (nj : j ≠ i) : w j = 0 := by
    simp [w,value,same (j,true) (by simp [nj]),same (j,false) (by simp [nj])]
  have diff : w i ≠ 0 := by
    cases a
    · have h := same (i,true) (by simp)
      cases a : X (i,false) <;> cases b : Y (i,false) <;> simp [w,value,h,a,b,bit] at ne ⊢ <;> omega
    · have h := same (i,false) (by simp)
      cases a : X (i,true) <;> cases b : Y (i,true) <;> simp [w,value,h,a,b,bit] at ne ⊢ <;> omega
  have u : imb X - imb Y = w i := (eq _).trans (oneSum w i zero)
  omega

def protect (b : State m A) := if b.z then read b.Y else read b.X

theorem unchanged (h : Bounds t) (e : Edit t b c) (eq : b.z = c.z) :
    protect b = protect c := by
  obtain ⟨p,q,d⟩ := e
  rw [ordinary_iff h,Row] at p q
  unfold protect
  rw [eq] at p ⊢
  cases z : c.z <;> simp only [z,Bool.false_eq_true,ite_true,ite_false] at p q ⊢
  · rcases d with ⟨_,_,_,flip⟩|⟨_,r,_⟩|⟨_,r,_⟩|⟨bad,_⟩
    · have := flip_imb flip; omega
    · rw [r]
    · rw [r]
    · contradiction
  · rcases d with ⟨_,r,_⟩|⟨_,_,_,flip⟩|⟨_,_,r,_⟩|⟨bad,_⟩
    · rw [r]
    · have := flip_imb flip; omega
    · rw [r]
    · contradiction

theorem crossing (g : Graph t Adj s f) (e : Edit t b c) (ne : b.z ≠ c.z) :
    Adj (protect b) (protect c) := by
  obtain ⟨p,q,d⟩ := e
  have same : b.X = c.X ∧ b.Y = c.Y ∧ b.aux = c.aux := by
    rcases d with ⟨x,_⟩|⟨x,_⟩|⟨x,_⟩|⟨_,ok⟩ <;> first | contradiction | exact ok
  obtain ⟨u,v,w⟩ := same
  have r : ell t c = ell t b := by rw [ell,ell,u,v,w]
  rw [ordinary_iff g.bounds,Row] at p q
  rw [r,←u,←v] at q
  unfold protect
  rw [←u,←v]
  cases eb : b.z <;> cases ec : c.z <;>
    simp only [eb,ec,ne_eq,not_true_eq_false,Bool.false_eq_true,ite_true,ite_false] at p q ne ⊢
  · exact (g.decode b (by omega)).2.2
  · exact g.symm (g.decode b (by omega)).2.2

theorem project (g : Graph t Adj s f) {n : Nat} (p : Count (Edit t) toll b c n) :
    Count Adj (fun _ _ => 1) (protect b) (protect c) n := by
  induction p with
  | stay => exact .stay _
  | @step a d e k h _ ih =>
    by_cases eq : a.z = d.z
    · rw [unchanged g.bounds h eq,toll,ite_eq_left eq,Nat.zero_add]
      exact ih
    · rw [toll,ite_eq_right eq]
      exact .step (crossing g h eq) ih

theorem project_count (g : Graph t Adj s f) {n : Nat}
    (h : Entry t b) (p : Count (Edit t) toll b c n) (q : Exit t c) :
    Count Adj (fun _ _ => 1) s f n := by
  obtain ⟨z,_,_,lhs,start⟩ := (entry_iff g.bounds b).mp h
  obtain ⟨z',_,_,rhs,stop⟩ := (exit_iff g.bounds c).mp q
  have a := g.uniqueStart (g.decode b lhs).2.2 start
  have d := g.uniqueEnd (g.decode c rhs).2.2 stop
  simpa only [protect,z,z',Bool.false_eq_true,ite_false,ite_true,a,d] using project g p

end Bloom.Logic
