import VertexDecision.TagAxis
import VertexDecision.Heights
import VertexDecision.Reframe
import VertexDecision.Edges

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate

variable {s : ℝ} {p l r x y z : V2} {A : Set V2} {xs : List V2}

structure Adjacent (A : Set V2) (l p r : V2) : Prop where
  left : l ∈ A
  right : r ∈ A
  incoming : StrictSide A l p
  outgoing : StrictSide A p r

def Tight (s : ℝ) (A : Set V2) (p : V2) :=
  ∃ l r, Adjacent A l p r ∧ Short (12*delta s) l p ∧ Short (12*delta s) p r

theorem Adjacent.of_list (h : Trail (StrictSide (Lock.Plate.corners xs)) xs z)
    (pre post : List V2) (e : xs = pre ++ l::p::r::post) :
    Adjacent (Lock.Plate.corners xs) l p r := by
  subst xs
  refine ⟨by simp [Lock.Plate.corners],by simp [Lock.Plate.corners],Trail.pair pre _ h,?_⟩
  apply Trail.pair (pre ++ [l]) post (z := z)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem turn_side (h : StrictSide A x y) : StrictSide (turn '' A) (turn x) (turn y) := by
  rintro _ ⟨q,hq,rfl⟩
  rcases h _ hq with rfl|rfl|t
  · exact .inl rfl
  · exact .inr (.inl rfl)
  right; right
  simp only [turn,det,Prod.fst_sub,Prod.snd_sub] at t ⊢
  linarith

theorem Tight.rotate (h : Tight s A p) : Tight s (turn '' A) (turn p) := by
  obtain ⟨a,b,g,i,j⟩ := h
  exact ⟨_,_,⟨Set.mem_image_of_mem _ g.left, Set.mem_image_of_mem _ g.right,
    turn_side g.incoming,turn_side g.outgoing⟩,i.turn,j.turn⟩

theorem Tight.size (h : Tight s A p) (r : Three A) (a : x ∈ A) (b : y ∈ A)
    (t : StrictSide A x y) (e : x = p ∨ y = p) : Short (12*delta s) x y := by
  obtain ⟨l,m,g,i,j⟩ := h
  rcases e with rfl|rfl
  · rwa [Perimeter.unique r t g.outgoing b g.right]
  suffices x = l by rwa [this]
  by_contra n
  have u := ((t l g.left).resolve_left (Ne.symm n)).resolve_left (Perimeter.any r g.incoming)
  have v := ((g.incoming x a).resolve_left n).resolve_left (Perimeter.any r t)
  simp only [det,Prod.fst_sub,Prod.snd_sub] at u v
  linarith

theorem Adjacent.high (h : Adjacent A l p r) (a : l.2 < p.2) (b : r.2 < p.2)
    (m : z ∈ A) (d : z ≠ p) : z.2 < p.2 := by
  by_cases i : z = l
  · rwa [i]
  by_cases j : z = r
  · rwa [j]
  have u := ((h.incoming z m).resolve_left i).resolve_left d
  have t := ((h.outgoing z m).resolve_left d).resolve_left j
  have w := h.outgoing.weak h.left
  by_contra! e
  have f := mul_pos u (sub_pos.mpr b)
  have k := mul_pos t (sub_pos.mpr a)
  have g := mul_nonneg w (sub_nonneg.mpr e)
  simp only [det,Prod.fst_sub,Prod.snd_sub] at f k g
  linarith

end VertexDecision.Trace.Build
