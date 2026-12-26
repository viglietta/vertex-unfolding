import VertexDecision.WestShape
import VertexDecision.TreeReduction

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

namespace Design
variable (D : Design Q s)

theorem tag_min {x : V2} (a : Usable Q s u w c) (h : x ∈ D.screen u w c) :
    D.lowerX - 1 + 2*s/5 ≤ x.1 := by
  obtain ⟨v,r,t⟩ := next_to a.active
  have e : 2*(D.midpoint u w).1 = (D.spot u).1 + (D.spot v).1 := by
    rw [midpoint,t.midpoint,spot,spot]
    simp only [pivot,center,moved,Prod.fst_add,pos,t.together]
    ring
  have k := (abs_le.mp ((D.screen_region u w c).near h).1).1
  rw [Prod.fst_sub] at k
  linarith [(D.spot_bound u).1,(D.spot_bound v).1,D.tiny.sm]

theorem bay_min (z : Slot) (a : Fin 8) (h : z.used (n+3*m)) :
    D.lowerX + 70 ≤ (D.atPin z a).1 := by
  have b := base_west (firstPort z a)
  have x : (-1400:ℝ) ≤ (firstPort z a).base.1 := by exact_mod_cast b.1
  have y : (20480:ℝ)*z.left.col-11640 ≤ (firstPort z a).base.1 := by
    exact_mod_cast (show 20480*(z.left.col:ℤ)-11640 ≤ (firstPort z a).base.1 from b.2)
  have q := D.col_min (endpoints h).1
  change _ ≤ 2*((firstPort z a).base.1:ℝ)+(D.pos z.left).1
  unfold lowerX
  by_cases l : z.left.col = 0
  · simp only [l,Nat.cast_zero] at q
    linarith
  · have m : (1:ℝ) ≤ z.left.col := by exact_mod_cast (by omega : 1 ≤ z.left.col)
    linarith

theorem main_min {x : V2} (h : x ∈ D.region u) : D.lowerX - 1 + 2*s/5 ≤ x.1 := by
  have r (e : (pointOf Q u).1 ≠ -7682) (k : Within (D.spot u) (D.region u)) :
      D.lowerX - 1 + 2*s/5 ≤ x.1 := by
    have a := (abs_le.mp (k _ h).1).1
    rw [Prod.fst_sub] at a
    linarith [(D.spot_bound u).2 e,D.tiny.sm]
  rcases placements u with ⟨g,rfl⟩|⟨p,i,rfl⟩|⟨z,a,d,f⟩
  · by_cases e : (padAt g).1 = -7682
    · obtain ⟨b,k⟩ := west_kind Q g e
      change x ∈ D.draw (.inl g) '' (latticeDesc Q g).cornerSet s at h
      rw [k] at h
      obtain ⟨v,hv,rfl⟩ := h
      have g' := west_shape (x:=v) (b:=b) D.tiny hv
      rw [D.aligned (by trivial),post,←D.spot_west g e]
      change (D.pos (node g.1) + keyMap (center (padAt g)) E N v).1 ≥ _
      change _ ≥ (center (padAt g)+D.pos (node g.1)).1 - 1 + 2*s/5
      simp [keyMap,world,place,E,N,westPoint,quarter,turn,short] at g' ⊢
      linarith
    · apply r e
      rw [D.region_pad]
      exact pad_within D.scale D.board _ _ (home_used (Q:=Q) (.inl g))
  · apply r
    · have t := (twig_west (Q:=Q) ⟨p,.inl i⟩).1
      omega
    · rw [D.region_wire]
      exact Port.wire_within D.scale D.board p.use _ _
  · have k := (abs_le.mp (((D.window f).1 x h).1.1)).1
    rw [Prod.fst_sub,D.start] at k
    linarith [D.bay_min z a f.live.1,D.tiny.sm]

theorem assembly_min (u : Main Q ⊕ Tags (describe Q (s^4))) (x : V2)
    (h : x ∈ Lock.Plate.corners (sheet (describe Q (s^4)) s u)) :
    (D.assembly (.inl (.inl (westTile _))) (westPoint s)).1 ≤ (D.assembly u x).1 := by
  change (D.draw (.inl _) _).1 ≤ _
  rw [D.start_x]
  cases u with
  | inl u => exact D.main_min (u:=u) ⟨_,h,rfl⟩
  | inr t =>
    have q : D.assembly (.inr t) x ∈ D.assembly (.inr t) ''
        Lock.Plate.corners (sheet (describe Q (s^4)) s (.inr t)) := ⟨x,h,rfl⟩
    rw [D.face_eq] at q
    exact D.tag_min t.property q

end Design

open scoped Classical

def westAnchor (Q : Fin m → Equation (Fin n)) (h : Tiny s) : (machine Q h).Flag :=
  ⟨.inl (.inl (westTile _)),westPoint s,west_mem Q s⟩

theorem westAnchor_ok (Q : Fin m → Equation (Fin n)) (h : Tiny s) :
    let o := westAnchor Q h
    (∀ i, (machine Q h).pin i ≠ o) ∧
      (Satisfiable Q → ∃ f, Installed (describe Q (s^4)) s (graph Q) (socket Q) f ∧
        ∀ x : (machine Q h).Flag, (f o.1 o.2.val).1 ≤ (f x.1 x.2.val).1) := by
  let G := skeleton Q (Scale.fourth h.1 h.sm)
  let y : Main Q := .inl (westTile _)
  let o : (machine Q h).Flag := ⟨.inl y,westPoint s,west_mem Q s⟩
  refine ⟨?_,fun sat => ?_⟩
  · intro i e
    have l : G.extended.endAt i = .inl y := congrArg Sigma.fst e
    have k : G.joint s i = westPoint s := congrArg (fun p : (machine Q h).Flag => p.2.val) e
    have no (v : Main Q) (z : Flag) (active : (G.kind v).required z = true) (a : v=y)
        (b : (G.kind v).atFlag s z = westPoint s) : False := by
      subst v
      exact west_free Q h z active b
    rcases i with (i|t)|(i|t)
    · exact no _ _ (G.active (.inl i)) (Sum.inl.inj l) k
    · exact no _ _ (marking t) (Sum.inl.inj l) k
    · exact no _ _ (G.active (.inr i)) (Sum.inl.inj l) k
    · change Sum.inr t = (Sum.inl y : G.Panels) at l
      contradiction
  · obtain ⟨D⟩ := design h sat
    exact ⟨D.assembly,D.installed,fun x => D.assembly_min x.1 x.2.val x.2.property⟩

theorem unpinned (Q : Fin m → Equation (Fin n)) (h : Tiny s) :
    ∃ o : (machine Q h).Flag, (∀ i, (machine Q h).pin i ≠ o) ∧
      (Satisfiable Q → ∃ f, Installed (describe Q (s^4)) s (graph Q) (socket Q) f ∧
        ∀ x : (machine Q h).Flag, (f o.1 o.2.val).1 ≤ (f x.1 x.2.val).1) :=
  ⟨westAnchor Q h,westAnchor_ok Q h⟩

end VertexDecision.Trace.Build
