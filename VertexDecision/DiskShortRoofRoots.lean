import VertexDecision.DiskShortRoofSeam

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

variable [Fintype D] (G : Garden m M B t' N) (L : Port M B)
namespace Garden

variable {x y : V2}

def tip (L : Port M B) (b : Bool) := if b then L.b else L.a

theorem root_view (b : Bool) (h : d ∈ m.G.region (m.s,b)) (k : x ∈ G.placed L d) :
    let f := m.G.port (m.s,b)
    ∃ y, G.pose L f y = x ∧
      ((d = f ∧ roof M (G.pole f) y) ∨ y.2+3*t' f/8 < (G.pole f).2) := by
  obtain ⟨y,p⟩ := G.packed L (m.root b) _ h x k
  refine ⟨y,p.eq,?_⟩
  have e : G.mark (m.G.port (m.s,b)) = G.pole (m.G.port (m.s,b)) := by
    exact (congrArg (G.jar (m.G.port (m.s,b))).atPin (congrArg G.slot (at_entry (m.root b)))).trans
      (G.bare_root _ rfl).2.symm
  rcases p.low with ⟨rfl,mbr⟩|lt
  · have cover := (G.jar _).top y
      (show y ∈ (G.jar (m.G.port (m.s,b))).full from mbr.resolve_right
        (by rw [(G.bare_root _ rfl).1]; simp))
    change roof M (G.mark _) y ∨ y.2+3*t' _/8 < (G.mark _).2 at cover
    rw [e] at cover
    exact cover.imp (fun a => ⟨rfl,a⟩) id
  exact .inr (lt.trans_le (G.above _))

theorem levels (b : Bool) (h : d ∈ m.G.region (m.s,b)) (k : x ∈ G.placed L d) :
    (if b then L.b.2 ≤ x.2 else x.2 ≤ L.a.2) ∧
    (x.2 = (tip L b).2 → d = m.G.port (m.s,b) ∧ x = tip L b) := by
  obtain ⟨y,rfl,z⟩ := G.root_view L b h k
  rw [G.set_root]
  have le : y.2 ≤ (G.pole (m.G.port (m.s,b))).2 ∧
      (y.2 = (G.pole (m.G.port (m.s,b))).2 → d = m.G.port (m.s,b) ∧
      y = G.pole (m.G.port (m.s,b))) := by
    rcases z with ⟨u,r⟩|t
    · have a := r.le G.big
      exact ⟨a.1,fun j => ⟨u,a.2 j⟩⟩
    have p := G.tp (m.G.port (m.s,b))
    exact ⟨by linarith only [p,t],fun j => by linarith only [p,t,j]⟩
  cases b <;> simp only [tip,Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · simp [shift,le.1]
    intro h
    simp only [shift,Prod.snd_add,Prod.snd_sub] at h
    obtain ⟨eq,q⟩ := le.2 (by linarith only [h])
    exact ⟨eq,by rw [q,shift_start]⟩
  constructor
  · simp [invert,le.1]
  intro h
  simp only [invert,Prod.snd_add,Prod.snd_sub] at h
  obtain ⟨eq,q⟩ := le.2 (by linarith only [h])
  exact ⟨eq,by rw [q,invert_start]⟩

omit [Fintype D] in
theorem groups (m : Dock D E) (d : D) :
    d ∈ m.G.region (m.s,false) ∨ d ∈ m.G.region (m.s,true) := by
  by_cases h : d ∈ m.G.region (m.s,true)
  · exact .inr h
  exact .inl ((opposite m.tree (m.s,false) d).mpr h)

theorem split (h : d ∈ m.G.region (m.s,false)) (k : f ∈ m.G.region (m.s,true)) :
    Disjoint (G.placed L d) (G.placed L f) := by
  refine Set.disjoint_left.mpr fun x a b => ?_
  have l := G.levels L false h a
  have r := G.levels L true k b
  have u : x.2 ≤ L.a.2 := l.1
  have v : L.b.2 ≤ x.2 := r.1
  have z := L.bridge.floor _ L.bridge.finish
  have q := (l.2 (u.antisymm (z.trans v))).2
  have t := (r.2 ((u.trans z).antisymm v)).2
  exact L.bridge.diff (q.symm.trans t)

theorem separate (ne : d ≠ f) (h : x ∈ G.placed L d) (j : x ∈ G.placed L f) :
    G.seam L d f x ∨ G.seam L f d x := by
  rcases groups m d with a|a <;> rcases groups m f with b|b
  · exact G.clear L (m.root false) a b ne h j
  · exact (Set.disjoint_left.mp (G.split L a b) h j).elim
  · exact (Set.disjoint_left.mp (G.split L b a) j h).elim
  exact G.clear L (m.root true) a b ne h j

theorem middle (k : x ∈ G.placed L d) (l : x ∈ L.area) :
    ∃ b, d = m.G.port (m.s,b) ∧ x = tip L b := by
  rcases groups m d with a|a
  · have r := G.levels L false a k
    exact ⟨false,r.2 (le_antisymm r.1 (L.bridge.floor _ l))⟩
  obtain ⟨y,e,z⟩ := G.root_view L true a k
  rw [G.set_root,ite_eq_left rfl] at e
  have t := L.approach l e.symm (z.imp And.right id) (G.short _)
  rw [t,invert_start] at e
  exact ⟨true,(G.levels L true a k).2 (congrArg Prod.snd e.symm)⟩

theorem touches (b : Bool) : tip L b ∈ G.placed L (m.G.port (m.s,b)) :=
  ⟨_,G.pin_on _,G.root_seat L b⟩

end Garden

end VertexDecision.DiskSection.ShortBand.Profile.Roof
