import VertexDecision.Insert
import VertexDecision.Contact

namespace VertexDecision.Trace
open Rail

abbrev Plans := Slot → Plan

def paths (L : ℕ) (A : Plans) (v : Node) : Set Pt :=
  {p | v.foot 160 p ∨ ∃ s : Slot, s.used L ∧ s.joins (A s) v p}

def carrier (L : ℕ) (A : Plans) (v : Node) := expand (paths L A v)

variable {L : ℕ} {A : Plans} {v w : Node} {p q : Pt} {s : Slot} {i : Fin 8} {r : Pole}

theorem paths_apart (h : p ∈ paths L A v) (k : q ∈ paths L A w) (c : near 12 p q) : v=w := by
  rcases h with a|⟨s,_,a⟩ <;> rcases k with b|⟨t,_,b⟩
  · exact apart (by decide) a b (c.mono (by decide))
  · exact (Slot.alongside b a c.flip).symm
  · exact Slot.alongside a b c
  · by_cases e : s=t
    · subst t; exact Slot.opposite a b c
    · exact Slot.neighboring a b e c

theorem paths_join (L : ℕ) (A : Plans) (v : Node) :
    connected (paths L A v) (v.origin 160) := by
  have h := route (by decide : (0:ℤ)<160) v
  have base (x) (e : v.foot 160 x) : walk (paths L A v) (v.origin 160) x :=
    (h.2 x e).map id (fun _ k => Or.inl k) (fun _ _ k => k)
  refine ⟨Or.inl h.1,?_⟩
  rintro x (e|⟨s,j,k⟩)
  · exact base x e
  rcases k with ⟨eq,b,u,rfl⟩|⟨eq,b,u,rfl⟩
  · have z := ((upper_path (A s)).2 b u).map (T := paths L A v) s.bring
      (fun q e => Or.inr ⟨s,j,Or.inl ⟨eq,q,e,rfl⟩⟩) s.keep_step
    rw [s.entry_eq] at z
    exact (base _ (by rw [eq]; exact (s.ports (by decide)).1)).trans z
  · have z := ((lower_path (A s)).2 b u).map (T := paths L A v) s.bring
      (fun q e => Or.inr ⟨s,j,Or.inr ⟨eq,q,e,rfl⟩⟩) s.keep_step
    rw [s.exit_eq] at z
    exact (base _ (by rw [eq]; exact (s.ports (by decide)).2)).trans z

theorem slot_clear (h : p ∈ paths L A v) (s : Slot) (i : Fin 8) :
    ¬ near 12 p (s.bring (a i)) := by
  have z : near 351 (s.bring (a i)) s.origin := by
    rw [← s.centered,s.keep_near]
    have := Rail.span i
    simp only [near,a,Prod.fst_zero,Prod.snd_zero,abs_lt]
    omega
  intro c
  rcases h with g|⟨t,_,g⟩
  · exact clear (by decide) g s.bay ((c.plus z).mono (by decide))
  have same : t=s := Slot.separated (u := 160) (by decide)
    ((((Slot.collar g).1.flip.plus c).plus z).mono (by decide))
  subst t
  rcases g with ⟨_,x,e,rfl⟩|⟨_,x,e,rfl⟩
  · exact cavity e i ((s.keep_near _ _ _).mp c)
  · exact lower_cavity e i ((s.keep_near _ _ _).mp c)

theorem access (used : s.used L) (h : A s i = some r) :
    s.bring (r.endPt+a i) ∈ paths L A s.left ∧ s.bring (a i-r.endPt) ∈ paths L A s.right :=
  ⟨Or.inr ⟨s,used,Or.inl ⟨rfl,_,(corners h).1,rfl⟩⟩,
   Or.inr ⟨s,used,Or.inr ⟨rfl,_,(corners h).2,rfl⟩⟩⟩

theorem carrier_connected (L : ℕ) (A : Plans) (v : Node) :
    connected (carrier L A v) (start (v.origin 160)) := (paths_join L A v).expand_path

theorem carrier_mask (a : p ∈ carrier L A v) : mask p.1 p.2 := by
  obtain ⟨_,_,k⟩ := a
  exact stamp_mask k

theorem carrier_apart (ne : v ≠ w) (a : p ∈ carrier L A v)
    (b : q ∈ carrier L A w) : ¬ near 44 p q :=
  margin (u := 12) (S := paths L A v) (T := paths L A w)
    (fun _ h _ k c => ne (paths_apart h k c)) a b

theorem free (h : p ∈ carrier L A v) (s : Slot) (i : Fin 8) :
    ¬ near 46 p (anchor (s.bring (a i))) := by
  obtain ⟨x,h,g⟩ := h
  have b := bound_stamp g
  have c := slot_clear h s i
  simp only [near,anchor,abs_le,abs_lt] at b c ⊢
  omega

end VertexDecision.Trace
