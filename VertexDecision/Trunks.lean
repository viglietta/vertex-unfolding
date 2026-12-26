import VertexDecision.Walk

namespace VertexDecision.Trace
open Relation

def mainPath (u : ℤ) (first : Bool) : Set Pt := {p | regular u first p.1 p.2}
def sidePath (u : ℤ) : Set Pt := {p | middle u p.1 p.2}

variable {u x y : ℤ} {first : Bool}

theorem main_wing (up : 0 < u) (h : wing u x y) :
    walk (mainPath u first) (0,0) (x,y) := by
  have a : walk (mainPath u first) (0,0) (10*u,0) := by
    apply row
    intro t l r
    exact .inr (.inl ⟨rfl,by omega,by omega⟩)
  have b : walk (mainPath u first) (10*u,0) (10*u,y) := by
    apply col
    intro t l r
    unfold wing at h
    exact .inr (.inr (.inl (.inl ⟨rfl,by omega,by omega⟩)))
  rcases h with ⟨rfl,_,_⟩|⟨k,l,m⟩
  · exact a.trans b
  · refine (a.trans b).trans (row _ ?_)
    intro t v w
    exact .inr (.inr (.inl (.inr ⟨by omega,by omega,m⟩)))

theorem main_connected (up : 0 < u) (first : Bool) :
    connected (mainPath u first) (0,0) := by
  refine ⟨.inl ⟨rfl,.inl (by omega),by omega⟩,?_⟩
  rintro ⟨x,y⟩ h
  change regular u first x y at h
  rcases h with ⟨rfl,l,r⟩|⟨rfl,l,r⟩|a|b
  · apply col
    intro t v w
    exact .inl ⟨rfl,by rcases l with l|⟨f,l⟩; exact .inl (by omega); exact .inr ⟨f,by omega⟩,
      by omega⟩
  · apply row
    intro t v w
    exact .inr (.inl ⟨rfl,by omega,by omega⟩)
  · exact main_wing up a
  · have t := main_wing (first := false) up b
    have symm : ∀ p ∈ mainPath u false, -p ∈ mainPath u first := by
      intro p h
      simp [mainPath,regular,wing] at h ⊢
      omega
    have g := t.map (T := mainPath u first) (fun p => -p) symm (by
      intro p q e
      simpa only [step,Prod.fst_neg,Prod.snd_neg,neg_sub_neg,abs_sub_comm] using e)
    simpa using g

theorem side_arm (up : 0 < u) (h : branch u x y) :
    walk (sidePath u) (0,0) (x,y) := by
  have a (t : ℤ) (l : 0 ≤ t) (r : t ≤ 5*u) : walk (sidePath u) (0,0) (t,0) := by
    apply row
    intro z m n
    exact .inr (.inl (.inl ⟨by omega,by omega,rfl⟩))
  have b : walk (sidePath u) (0,0) (5*u,y) := by
    refine (a _ (by omega) le_rfl).trans (col _ ?_)
    intro t l r
    unfold branch at h
    exact .inr (.inl (.inr (.inl ⟨rfl,by omega,by omega⟩)))
  rcases h with ⟨l,r,rfl⟩|⟨rfl,_,_⟩|⟨k,l,m⟩
  · exact a x l r
  · exact b
  · refine b.trans (row _ ?_)
    intro t v w
    exact .inr (.inl (.inr (.inr ⟨by omega,by omega,m⟩)))

theorem side_connected (up : 0 < u) : connected (sidePath u) (0,0) := by
  have symm : ∀ p ∈ sidePath u, -p ∈ sidePath u := by
    intro p h
    simp only [sidePath,Set.mem_ofPred,middle,Prod.fst_neg,Prod.snd_neg,neg_neg] at h ⊢
    rcases h with a|a|a
    · exact .inl ⟨by omega,by omega,by omega⟩
    · exact .inr (.inr a)
    · exact .inr (.inl a)
  refine ⟨.inl ⟨rfl,by omega,by omega⟩,?_⟩
  rintro ⟨x,y⟩ h
  change middle u x y at h
  rcases h with ⟨rfl,l,r⟩|a|b
  · apply col
    intro t v w
    exact .inl ⟨rfl,by omega,by omega⟩
  · exact side_arm up a
  · exact turn_back (side_arm up b) symm

def Node.origin (u : ℤ) (v : Node) : Pt := (32*u*v.col,v.Y u)

theorem route (up : 0 < u) (v : Node) :
    connected {p | v.foot u p} (v.origin u) := by
  cases v with
  | main i j =>
    have h := (main_connected up (decide (i=0))).shift ((Node.main i j).origin u)
    rw [show ((0,0) : Pt) = 0 from rfl,zero_add] at h
    exact h
  | aux i j =>
    have h := (side_connected up).shift ((Node.aux i j).origin u)
    rw [show ((0,0) : Pt) = 0 from rfl,zero_add] at h
    exact h

end VertexDecision.Trace
