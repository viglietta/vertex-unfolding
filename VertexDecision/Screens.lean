import VertexDecision.PostIndex
import VertexDecision.PairTags

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

namespace Design
variable (D : Design Q s)

def spot (u : Main Q) := moved D.F D.W (home Q u) (pointOf Q u)

theorem shift_x {v : Node} (h : v.used (n+3*m)) :
    (D.pos v).1 = (D.pts v.col 0).1 := by
  have r := (small_steps D.scale D.board).col v h
  simp only [dx,F,shifts_bodies] at r
  exact r

theorem shift_y {v : Node} (h : v.used (n+3*m)) :
    |(D.pos v).2 - (D.pts 0 v.row).2| ≤ 1/100 := by
  cases v with
  | main i j =>
    rw [D.pos_main,D.layout.1.y i j h.1 h.2]
    simp [Node.row]
  | aux i j =>
    rw [D.pos_aux,Node.row,←D.layout.1.y (i+1) j h.1 (Nat.le_of_lt h.2)]
    change |(VertexDecision.Array.extra D.pts i j - D.pts (i+1) j).2| ≤ _
    rw [extra_step D.layout.1 h.1 h.2.le]
    exact (D.sx h.1).trans (by linarith [D.scale.drift])

theorem near_pos (e : near 5 (pointOf Q u) (pointOf Q v)) :
    Near (1/5) (D.pos (home Q u)-D.pos (home Q v)) := by
  have l := located u
  have r := located v
  have a : |((home Q u).col:ℝ)-(home Q v).col| ≤ 4 ∧
      |((home Q u).row:ℝ)-(home Q v).row| ≤ 4 := by
    have d : |((home Q u).col:ℤ)-(home Q v).col| ≤ 4 ∧
        |((home Q u).row:ℤ)-(home Q v).row| ≤ 4 := by
      simp only [Located,near,abs_lt,abs_le] at e l r ⊢
      omega
    exact_mod_cast d
  obtain ⟨i,j⟩ := Node.limits (home_used u)
  obtain ⟨x,y⟩ := Node.limits (home_used v)
  have b := telescope (f := fun i => 100*(D.pts i 0).1) (fun k h => by
    have q := abs_le.mp (D.sx h)
    simp only [xx] at q
    rw [abs_le]; constructor <;> linarith [D.scale.drift]) i x
  have k := telescope (f := fun j => 100*(D.pts 0 j).2) (fun k h => by
    have q := abs_le.mp (D.sy h)
    simp only [yy] at q
    rw [abs_le]; constructor <;> linarith [D.scale.drift]) j y
  have g := abs_le.mp (b.trans a.1)
  have f := abs_le.mp (k.trans a.2)
  have t := abs_le.mp (D.shift_y (home_used u))
  have s := abs_le.mp (D.shift_y (home_used v))
  simp only [Near,Prod.fst_sub,Prod.snd_sub,abs_le,D.shift_x (home_used u),D.shift_x (home_used v)]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem spot_move (h : Near 4 (D.spot u - D.spot v)) :
    Near (1/5) (D.pos (home Q u)-D.pos (home Q v)) :=
  D.near_pos (from_move (small_steps D.scale D.board) (home_used u) (home_used v)
    (located u) (located v) (by norm_num) (by norm_num : ((4:ℝ)+5)/2 < ((5:ℤ):ℝ)) h)

theorem screen_box (u : Main Q) (w : Pole) (c : Bool) (x : V2) (h : x ∈ D.screen u w c) :
    Near 2 (x-D.spot u) := by
  have a := (D.screen_region u w c).near h
  have k : D.midpoint u w = D.spot u + (side (posts Q u).up w).unit := by
    unfold midpoint spot moved pointOf Post.pivot pos
    abel
  rw [k] at a
  cases g : side (posts Q u).up w <;>
    simp [g,Near,abs_le,Pole.unit,E,N] at a ⊢ <;> repeat' apply And.intro
  all_goals linarith

theorem by_pivot (h : Couple Q s u v w r) (c : Bool) :
    tagRegion (pivot (pointOf Q u) (pointOf Q v)+D.pos (home Q u))
      (fx Q u w) (fy Q u w) (D.screen u w c) := by
  rw [← h.midpoint]
  exact D.screen_region u w c

theorem screens_clear (a : Usable Q s u w c) (b : Usable Q s p f d)
    (ne : (u,w,c) ≠ (p,f,d)) : Apart (D.screen u w c) (D.screen p f d) := by
  obtain ⟨v,r,x⟩ := next_to a.active
  obtain ⟨q,g,y⟩ := next_to b.active
  by_cases e : Near 4 (D.spot u-D.spot p)
  · by_cases l : pointOf Q u = pointOf Q p ∧ pointOf Q v = pointOf Q q
    · obtain rfl := point_unique x.standing y.standing l.1
      obtain rfl := x.determines y l.2
      exact D.attached_both x a b (fun h => ne (by rw [h]))
    by_cases k : pointOf Q u = pointOf Q q ∧ pointOf Q v = pointOf Q p
    · obtain rfl := point_unique x.standing y.other k.1
      obtain rfl := point_unique x.other y.standing k.2
      obtain rfl := x.rev.determines y rfl
      exact D.opposed x a b
    exact tag_tag x.step y.step l k (D.spot_move e) (D.by_pivot x c) (D.by_pivot y d)
  exact zone_gap (D.screen_box u w c) (D.screen_box p f d) (by norm_num; exact e)

theorem ordinary_clear (h : Couple Q s u v w r) (a : Usable Q s u w c) (e : solid Q p)
    (b : Within (D.spot p) (D.region p)) : Apart (D.screen u w c) (D.region p) := by
  by_cases l : pointOf Q u = pointOf Q p
  · obtain rfl := point_unique h.standing e l
    exact (D.beside h a).1
  by_cases k : pointOf Q v = pointOf Q p
  · obtain rfl := point_unique h.other e k
    exact (D.beside h a).2
  by_cases q : Near 4 (D.spot u-D.spot p)
  · exact tag_tile h.step l k (D.spot_move q) (D.by_pivot h c) b
  apply zone_gap (D.screen_box u w c) b
  intro v
  apply q
  exact ⟨v.1.trans (by norm_num),v.2.trans (by norm_num)⟩

theorem within {a b c d : Label} (h : solid Q p)
    (e : describe Q (s^4) p = .tile a b c d) : Within (D.spot p) (D.region p) := by
  rw [D.region_fixed h,e,offsetBy,Set.image_image]
  rintro _ ⟨x,hx,rfl⟩
  have y := (Lock.Plate.inside D.tiny.1 D.tiny.sm
    (show x ∈ Lock.Plate.corners (ordinary s a b c d) from hx)).square.near
  change Near 1 (D.pos (home Q p) + (posts Q p).placeAt x - (center (posts Q p).pt + D.pos (home Q p)))
  rw [add_comm (D.pos _),add_sub_add_right_eq_sub]
  unfold Post.placeAt
  cases (posts Q p).up <;> simp [Near,abs_le,keyMap,world,place,east,Pole.unit,E,N] at y ⊢ <;>
    repeat' apply And.intro
  all_goals linarith

end Design
end VertexDecision.Trace.Build
