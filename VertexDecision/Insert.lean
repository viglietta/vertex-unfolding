import VertexDecision.Rails
import VertexDecision.Footprint

namespace VertexDecision.Trace
open Rail

variable {p q r : Pt} {x y : ℤ}

theorem near.flip (h : near x p q) : near x q p := by
  simpa only [near,abs_sub_comm] using h

theorem near.mono (h : near x p q) (k : x ≤ y) : near y p q :=
  ⟨lt_of_lt_of_le h.1 k,lt_of_lt_of_le h.2 k⟩

theorem near.plus (h : near x p q) (k : near y q r) : near (x+y) p r := by
  simp only [near,abs_lt] at h k ⊢
  omega

namespace Slot

def origin (s : Slot) := s.bay.center 160
def swap : Slot → Bool
  | .rise _ _ | .link _ _ => true
  | _ => false

def bring (s : Slot) (p : Pt) := (if s.swap then p.swap else p) + s.origin

theorem entry_eq (s : Slot) : s.bring (-640,0) = s.entry 160 := by
  cases s <;> ext <;> simp [bring,entry,dir,origin,swap] <;> ring

theorem exit_eq (s : Slot) : s.bring (640,0) = s.exitPt 160 := by
  cases s <;> ext <;> simp [bring,exitPt,dir,origin,swap] <;> ring

theorem keep_step (s : Slot) (p q : Pt) (h : step p q) : step (s.bring p) (s.bring q) := by
  cases e : s.swap <;> simpa [bring,e,step,add_comm] using h

theorem keep_near (s : Slot) (x : ℤ) (p q : Pt) :
    near x (s.bring p) (s.bring q) ↔ near x p q := by
  cases e : s.swap <;> simp [bring,e,near,and_comm]

@[simp] theorem centered (s : Slot) : s.bring 0 = s.origin := by simp [bring]

def joins (s : Slot) (b : Plan) (v : Node) (p : Pt) :=
  (v = s.left ∧ p ∈ s.bring '' Rail.upper b) ∨
  (v = s.right ∧ p ∈ s.bring '' Rail.lower b)

variable {s t : Slot} {v w : Node} {b : Plan}

theorem opposite (h : s.joins b v p) (k : s.joins b w q) (c : near 12 p q) : v=w := by
  rcases h with ⟨rfl,a,e,rfl⟩|⟨rfl,a,e,rfl⟩ <;>
    rcases k with ⟨rfl,d,f,rfl⟩|⟨rfl,d,f,rfl⟩
  · rfl
  · exact (opposed e f ((s.keep_near _ _ _).mp c)).elim
  · exact (opposed f e ((s.keep_near _ _ _).mp c.flip)).elim
  · rfl

theorem collar (h : s.joins b v p) :
    near 641 p s.origin ∧
    (near 627 p s.origin ∨ ∃ z, v.foot 160 z ∧ near 14 p z) := by
  rcases h with ⟨rfl,a,e,rfl⟩|⟨rfl,a,e,rfl⟩
  · obtain ⟨l,r,d,u,k⟩ := Rail.inside e
    suffices g : near 641 a 0 ∧ (near 627 a 0 ∨ near 14 a (-640,0)) by
      rw [← s.centered,s.keep_near,s.keep_near]
      exact ⟨g.1,g.2.imp_right fun m => ⟨_,(s.ports (by decide : (0:ℤ)<160)).1,
        by rw [← s.entry_eq,s.keep_near]; exact m⟩⟩
    simp only [near,abs_lt,Prod.fst_zero,Prod.snd_zero]
    omega
  · have m := Rail.inside (p := -a) e
    simp only [Prod.fst_neg,Prod.snd_neg] at m
    suffices g : near 641 a 0 ∧ (near 627 a 0 ∨ near 14 a (640,0)) by
      rw [← s.centered,s.keep_near,s.keep_near]
      exact ⟨g.1,g.2.imp_right fun k => ⟨_,(s.ports (by decide : (0:ℤ)<160)).2,
        by rw [← s.exit_eq,s.keep_near]; exact k⟩⟩
    simp only [near,abs_lt,Prod.fst_zero,Prod.snd_zero]
    omega

theorem alongside (h : s.joins b v p) (k : w.foot 160 q) (n : near 12 p q) : v=w := by
  rcases (collar h).2 with c|⟨z,g,d⟩
  · exact (clear (by decide) k s.bay ((n.flip.plus c).mono (by decide))).elim
  · exact apart (by decide) g k ((d.flip.plus n).mono (by decide))

theorem neighboring (h : s.joins b v p) {d : Plan} (k : t.joins d w q)
    (ne : s ≠ t) (n : near 12 p q) : v=w := by
  obtain ⟨a,c⟩ := collar h
  obtain ⟨e,f⟩ := collar k
  rcases c with c|⟨z,g,m⟩
  · exact (ne (separated (u := 160) (by decide)
      (((c.flip.plus n).plus e).mono (by decide)))).elim
  rcases f with f|⟨z',g',m'⟩
  · exact (ne (separated (u := 160) (by decide)
      (((a.flip.plus n).plus f).mono (by decide)))).elim
  exact apart (by decide) g g' (((m.flip.plus n).plus m').mono (by decide))

end Slot
end VertexDecision.Trace
