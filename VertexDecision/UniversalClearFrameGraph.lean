import VertexDecision.UniversalClearFrameScale

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

open VertexDecision.Universal.Wire (Frame)

variable {l t : Frame u h Q} {p : XY} {S T : Set V2}
open scoped Pointwise

theorem FramePin.edge (e : FramePin l t p) :
    (route u h Q).board.adj (.inl l) (.inl t) := by
  rcases e with e|e
  · exact ⟨_,(route u h Q).old.pins _ e,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,(route u h Q).old.pins _ e,.inr ⟨rfl,rfl⟩⟩

theorem frame_adj :
    (route u h Q).board.adj (.inl l) (.inl t) ↔ ∃ v, FramePin l t v := by
  refine ⟨?_,fun ⟨_,e⟩ => e.edge⟩
  rintro ⟨q,hq,eq⟩
  rcases List.mem_append.mp hq with a|a
  · rcases List.mem_append.mp a with b|b
    · obtain ⟨⟨i,j,x,y⟩,jPin,rfl⟩ := List.mem_map.mp b
      obtain rfl : x = y := Outlet.same (⟨i,j,x,y⟩ : Pin (Frame u h Q)) jPin
      simp only [Pin.map,Sum.inl.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨x,.inl jPin⟩
      exact ⟨x,.inr jPin⟩
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp b
    rcases eq with ⟨w,_⟩|⟨w,_⟩ <;> cases w
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp a
  rcases eq with ⟨_,w⟩|⟨_,w⟩ <;> cases w

theorem Transport.contact_graph (tr : Transport D M) (b : Bounded D (1/100))
    (ne : l ≠ t) :
    (frameHull M l ∩ frameHull M t).Nonempty ↔ (route u h Q).board.adj (.inl l) (.inl t) := by
  constructor
  · rintro ⟨x,hx,hy⟩
    rcases tr.frame_pairs b ne with a|⟨v,a⟩
    · have k := a.scaled hx hy
      rw [dist_self] at k
      exact ((mul_pos (Lattice.unit_pos h) (by norm_num : (0:ℝ) < 23/100)).not_ge k).elim
    exact a.1.edge
  intro e
  obtain ⟨v,a⟩ := frame_adj.mp e
  rw [(tr.pinned b a).scaled tr]
  exact Set.singleton_nonempty _

def Nearby (S T : Set V2) (r : ℝ) := ∀ x ∈ S, ∃ y ∈ convexHull ℝ T, dist x y ≤ r

theorem Nearby.hull (e : Nearby S T r) : Nearby (convexHull ℝ S) T r := by
  have a : S ⊆ convexHull ℝ T + Metric.closedBall 0 r := by
    intro x hx
    obtain ⟨y,hy,k⟩ := e x hx
    refine ⟨y,hy,x-y,?_,add_sub_cancel _ _⟩
    rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact k
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := convexHull_min a
    ((convex_convexHull ℝ T).add (convex_closedBall _ _)) hx
  exact ⟨y,hy,by simpa only [dist_eq_norm,add_sub_cancel_left,sub_zero] using
    Metric.mem_closedBall.mp hz⟩

theorem Transport.safe (tr : Transport D M) (b : Bounded D (1/100))
    (ne : l ≠ t) (diff : ¬ (route u h Q).board.adj (.inl l) (.inl t))
    (a : Nearby S (sheetArea M (.inl l)) (1/10))
    (c : Nearby T (sheetArea M (.inl t)) (1/10)) :
    Disjoint (convexHull ℝ S) (convexHull ℝ T) := by
  apply Set.disjoint_left.mpr
  intro x hs ht
  obtain ⟨y,hy,p⟩ := a.hull x hs
  obtain ⟨z,hz,q⟩ := c.hull x ht
  have d := tr.unpinned b ne (fun _ e => diff e.edge) hy hz
  rw [dist_comm] at p
  linarith only [p,q,d,dist_triangle y x z]

end VertexDecision.Universal.Distance
