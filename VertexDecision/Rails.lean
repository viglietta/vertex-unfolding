import VertexDecision.Leads

namespace VertexDecision.Trace.Rail
open Relation

abbrev Plan := Fin 8 → Option Pole
def atX (i : Fin 8) : ℤ := 100*i.val-350
def flip (i : Fin 8) : Fin 8 := ⟨7-i.val,by omega⟩
def a (i : Fin 8) : Pt := (atX i,0)
def reverse (b : Plan) : Plan := fun i => b (flip i)

@[simp] theorem twice (i : Fin 8) : flip (flip i) = i := by
  apply Fin.ext
  simp only [flip]
  omega

@[simp] theorem reflect (i : Fin 8) : atX (flip i) = -atX i := by
  simp only [atX,flip]
  omega

theorem span (i : Fin 8) : -350 ≤ atX i ∧ atX i ≤ 350 := by
  unfold atX
  omega

theorem separate {i j : Fin 8} (h : |atX i-atX j| < 100) : i=j := by
  rw [abs_lt] at h
  unfold atX at h
  exact Fin.ext (by omega)

def line (p : Pt) :=
  (-640 ≤ p.1 ∧ p.1 ≤ -550 ∧ p.2=0) ∨
  (p.1= -550 ∧ 0 ≤ p.2 ∧ p.2 ≤ 60) ∨
  (-550 ≤ p.1 ∧ p.1 ≤ 350 ∧ p.2=60)

def upper (b : Plan) : Set Pt :=
  {p | line p ∨ ∃ i r, b i = some r ∧ r.lead (p-a i)}
def lower (b : Plan) : Set Pt := {p | -p ∈ upper (reverse b)}

variable {b : Plan} {p q : Pt} {i : Fin 8} {r : Pole}

theorem lead_bounds (h : r.lead (p-a i)) :
    -374 ≤ p.1 ∧ p.1 ≤ 374 ∧ -24 ≤ p.2 ∧ p.2 ≤ 60 := by
  have := Pole.geometry h
  simp only [a,Prod.fst_sub,Prod.snd_sub,abs_le] at this
  have := span i
  omega

theorem opposed (u : p ∈ upper b) (v : q ∈ lower b) : ¬ near 12 p q := by
  rcases u with h|⟨i,r,e,f⟩ <;> rcases v with g|⟨j,s,k,l⟩
  · simp only [line,Prod.fst_neg,Prod.snd_neg,near,abs_lt] at h g ⊢
    omega
  · have w := lead_bounds l
    simp only [line,Prod.fst_neg,Prod.snd_neg,near,abs_lt] at h w ⊢
    omega
  · have w := lead_bounds f
    simp only [line,Prod.fst_neg,Prod.snd_neg,near,abs_lt] at g w ⊢
    omega
  · intro close
    have h := Pole.geometry f
    have w := Pole.geometry l
    have id : i = flip j := by
      apply separate
      simp only [a,Prod.fst_sub,Prod.fst_neg,near,abs_lt,abs_le,reflect] at h w close ⊢
      omega
    subst i
    change b (flip j) = some s at k
    have eq := Option.some.inj (k.symm.trans e)
    subst s
    apply Pole.apart f l
    simp only [a,near,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,abs_lt,reflect] at close ⊢
    omega

theorem cavity (u : p ∈ upper b) (i : Fin 8) : ¬ near 12 p (a i) := by
  intro h
  rcases u with m|⟨j,s,_,l⟩
  · have := span i
    simp only [near,a,line,abs_lt] at h m
    omega
  · have g := Pole.geometry l
    simp only [near,a,Prod.fst_sub,Prod.snd_sub,abs_eq_max_neg] at h g
    have e : i = j := by apply separate; rw [abs_lt]; omega
    subst i
    omega

theorem lower_cavity (u : p ∈ lower b) (i : Fin 8) : ¬ near 12 p (a i) := by
  intro h
  apply cavity u (flip i)
  simp only [near,a,Prod.fst_neg,Prod.snd_neg,reflect,abs_lt] at h ⊢
  omega

theorem inside (u : p ∈ upper b) :
    -640 ≤ p.1 ∧ p.1 ≤ 374 ∧ -24 ≤ p.2 ∧ p.2 ≤ 60 ∧ (p.1 < -550 → p.2=0) := by
  rcases u with h|⟨_,_,_,h⟩
  · unfold line at h; omega
  · have := lead_bounds h
    omega

theorem corners (h : b i = some r) :
    (r.endPt + a i) ∈ upper b ∧ (a i-r.endPt) ∈ lower b := by
  refine ⟨.inr ⟨i,r,h,by rw [add_sub_cancel_right]; exact r.end_mem⟩,
    Or.inr ⟨flip i,r,by simp [reverse,h],?_⟩⟩
  rw [show -(a i-r.endPt)-a (flip i) = r.endPt by ext <;> simp [a]]
  exact r.end_mem

theorem upper_path (b : Plan) : connected (upper b) (-640,0) := by
  have entry (x : ℤ) (k : -640 ≤ x) (l : x ≤ -550) :
      walk (upper b) (-640,0) (x,0) := by
    apply row
    intro t u v
    exact .inl (.inl ⟨by omega,by omega,rfl⟩)
  have rise (y : ℤ) (k : 0 ≤ y) (l : y ≤ 60) :
      walk (upper b) (-640,0) (-550,y) := by
    refine (entry _ (by decide) le_rfl).trans (col _ ?_)
    intro t u v
    exact .inl (.inr (.inl ⟨rfl,by omega,by omega⟩))
  have top (x : ℤ) (k : -550 ≤ x) (l : x ≤ 350) :
      walk (upper b) (-640,0) (x,60) := by
    refine (rise _ (by decide) le_rfl).trans (row _ ?_)
    intro t u v
    exact .inl (.inr (.inr ⟨by omega,by omega,rfl⟩))
  refine ⟨.inl (.inl ⟨le_rfl,by decide,rfl⟩),?_⟩
  rintro p (h|⟨i,r,e,f⟩)
  · obtain ⟨x,y⟩ := p
    simp only [line] at h
    rcases h with ⟨u,v,rfl⟩|⟨rfl,u,v⟩|⟨u,v,rfl⟩
    · exact entry x u v
    · exact rise y u v
    · exact top x u v
  · have m := span i
    have t := r.path.2 (p-a i) f
    have g := t.map (T := upper b) (·+a i) (by
      intro z h
      exact .inr ⟨i,r,e,by rw [add_sub_cancel_right]; exact h⟩)
      (by simp [step])
    rw [sub_add_cancel,show ((0,60):Pt)+a i=(atX i,60) by simp [a]] at g
    exact (top _ (by omega) m.2).trans g

theorem lower_path (b : Plan) : connected (lower b) (640,0) := by
  have t := upper_path (reverse b)
  refine ⟨by change -((640,0):Pt) ∈ upper (reverse b); simpa using t.1,?_⟩
  intro p h
  have g := (t.2 (-p) h).map (T := lower b) (fun z => -z)
    (by intro z u; simpa [lower] using u) (by
      intro x y e
      simpa only [step,Prod.fst_neg,Prod.snd_neg,neg_sub_neg,abs_sub_comm] using e)
  simpa using g

end VertexDecision.Trace.Rail
