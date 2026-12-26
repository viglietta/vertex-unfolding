import VertexDecision.MainDraw

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


theorem loose_cases {P : Twigs Q → Prop} (v : Twigs Q)
    (rigid : solid Q (.inr v) → P v)
    (hinge : ∀ {z} (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) l,
      P ⟨hTap use e l,.inr (8 : Fin 9)⟩)
    (bar : ∀ {z b} (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) w,
      P ⟨bTap use e true,.inr (barNo w)⟩) :
    P v := by
  by_cases h : solid Q (.inr v)
  · exact rigid h
  have k : ∀ u : Main Q, u = .inr v → P v := by
    intro u
    induction u using main_cases with
    | grid g => intro x; contradiction
    | wire p i => rintro ⟨⟩; exact (h rfl).elim
    | pair use e l => rintro ⟨⟩; exact (h rfl).elim
    | hinge use e j =>
      rcases j with (w|l)|i|i <;> rintro ⟨⟩
      · exact (h rfl).elim
      · exact hinge use e l
      · fin_cases i <;> exact (h rfl).elim
      · fin_cases i <;> exact (h rfl).elim
    | bar use e j =>
      rcases j with w|i|i <;> rintro ⟨⟩
      · exact bar use e w
      · exact (h (bank_fixed true i)).elim
      · exact (h (bank_fixed false i)).elim
  exact k _ rfl

namespace Design
variable (D : Design Q s)

theorem scaled (u : Main Q) (x : V2) (hx : x ∈ (describe Q (s^4) u).cornerSet s)
    (y : V2) (hy : y ∈ (describe Q (s^4) u).cornerSet s) :
    sq2 (D.draw u x - D.draw u y) = (describe Q (s^4) u).factor s * sq2 (x-y) := by
  by_cases h : solid Q u
  · rw [D.aligned h,D.aligned h,rigid_factor h,post,post,add_sub_add_left_eq_sub,Post.lengths]
  rcases u with g|v
  · exact (h trivial).elim
  revert hx hy
  induction v using loose_cases with
  | rigid h0 => exact (h h0).elim
  | hinge use e l =>
    intro hx hy
    change sq2 (D.originH _ + _ - (D.originH _ + _)) = _
    rw [add_sub_add_left_eq_sub]
    cases l
    · exact (D.bending use e).1.lower.2.2 _ hx _ hy
    · exact (D.bending use e).1.upper.2.2 _ hx _ hy
  | bar use e l =>
    intro hx hy
    cases l
    · change sq2 (D.originB _ + _ - (D.originB _ + _)) = _
      rw [add_sub_add_left_eq_sub]
      exact (D.bars_ready use e).1.cap.2 _ hx _ hy
    · change sq2 (D.originB _ + _ - (D.originB _ + _)) = _
      rw [add_sub_add_left_eq_sub]
      exact (D.bars_ready use e).1.long.2 _ hx _ hy

def Pinned (i : Edges Q) :=
  D.draw ((graph Q).left i) ((describe Q (s^4) ((graph Q).left i)).atFlag s (leftFlag Q i).flag) =
    D.draw ((graph Q).right i) ((describe Q (s^4) ((graph Q).right i)).atFlag s (rightFlag Q i).flag)

theorem side_pin (i : Edges Q) (h : (rightFlag Q i).isSide = true) : D.Pinned i := by
  obtain ⟨u,v,l,r⟩ : ∃ u v, leftFlag Q i = .face u ∧ rightFlag Q i = .face v := by
    have pair := matching Q (s^4) i
    cases a : leftFlag Q i <;> cases b : rightFlag Q i <;>
      rw [a,b] at pair <;> rw [b] at h <;> first | contradiction | exact ⟨_,_,rfl,rfl⟩
  obtain ⟨x,y,t⟩ := solid_edge r
  have g := anchors Q i
  rw [l,r] at g
  rw [Pinned,l,r,D.aligned x,D.aligned y,post,post,t]
  exact congrArg (_+·) ((Post.placeAt_pin _ _).trans
    ((Post.contact_pin g).trans (Post.placeAt_pin _ _).symm))

theorem head_center (z : Slot) (l : Bool) :
    D.pos (Port.owns ⟨z,3,l⟩) + top s z l = D.originH z + if l then 0 else D.gap z := by
  cases l <;> apply Prod.ext <;>
    simp [Port.owns,top,firstTip,Slide.N,N,originH,atPin,gap,diff] <;> ring

theorem pin (i : Edges Q) : D.Pinned i := by
  rcases i with a|v|t
  · exact D.side_pin _ rfl
  · by_cases h : solid Q (.inr v)
    · exact D.side_pin _ h
    induction v using loose_cases with
    | rigid h0 => exact (h h0).elim
    | @hinge z use e l =>
      change D.draw (hPlate use e l 7) (0,5/2*(3-s^2)) = D.originH z +
        path (if l then 0 else D.gap z) (D.bend z) 0
      rw [D.aligned (by rfl),post]
      change D.pos (Port.owns ⟨z,3,l⟩) + (sitePost z l 7).placeAt _ = _
      rw [post_tip]
      have k (p : V2) : path p (D.bend z) 0 = p := by simp [path,footpath,place]
      have q : stand (top s z l) (tang l) (normv l) (-(s^2)) (0,5/2*(3-s^2)) =
          top s z l := by apply Prod.ext <;> simp [stand,world,place] <;> ring_nf <;> simp
      rw [k,q,D.head_center]
    | @bar z b use e l =>
      cases l
      · exact congrArg (D.originB z+·) (D.bars_ready use e).1.cap.1.symm
      · change D.draw (composite use e true (bankNo true (.inl true))) (0,15/2) =
          D.originB z + footpath (D.postBar z) 0
        rw [D.aligned (by rfl),post]
        change D.pos z.left + (bankAt z true (.inl true)).placeAt _ = _
        rw [jaw_map]
        apply Prod.ext <;> norm_num [jawPose,stand,world,place,E,N,originB,atPin,baseB,footpath] <;> ring
  · have k (d : V2) : path d (D.bend (Trace.pin t)) E = D.bend (Trace.pin t) := by
      simp [path,footpath,place,E]
    exact congrArg (D.originH (Trace.pin t)+·) ((k 0).trans (k _).symm)

end Design
end VertexDecision.Trace.Build
