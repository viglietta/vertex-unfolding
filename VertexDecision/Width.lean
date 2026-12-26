import VertexDecision.Count
import VertexDecision.Strip

noncomputable section

namespace VertexDecision
open Flare Relation

def Width3 (f : V3 → Prop) (w : ℝ) : Prop :=
  ∃ p a b, f p ∧ f a ∧ f b ∧ dot3 (a-p) (b-p)^2 < sq3 (a-p) * sq3 (b-p) ∧
    ∀ s t : ℝ, sq3 (s • (a-p) + t • (b-p)) = 1 →
      ∃ x y, f x ∧ f y ∧ w < dot3 (s • (a-p) + t • (b-p)) (x-y)

namespace Width3

variable {F : Type} {face : F → V3 → Prop} (D : Development face)
variable {f : F} {w : ℝ}

private theorem dot_rigid {p a y x : V3}
    (ha : face f a) (hp : face f p) (hx : face f x) (hy : face f y) :
    dot2 (D.place f a - D.place f p) (D.place f x - D.place f y) =
      dot3 (a-p) (x-y) := by
  have pol2 (A P X Y : V2) :
      2*dot2 (A-P) (X-Y) = sq2 (A-Y) + sq2 (P-X) - sq2 (A-X) - sq2 (P-Y) := by
    simp only [dot2, sq2, Prod.fst_sub, Prod.snd_sub]
    ring
  have pol3 (A P X Y : V3) :
      2*dot3 (A-P) (X-Y) = sq3 (A-Y) + sq3 (P-X) - sq3 (A-X) - sq3 (P-Y) := by
    simp only [dot3, sq3, Prod.fst_sub, Prod.snd_sub]
    ring
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [pol2, pol3, D.rigid _ _ _ ha hy, D.rigid _ _ _ hp hx, D.rigid _ _ _ ha hx, D.rigid _ _ _ hp hy]

private theorem nondegenerate {p a b : V3}
    (hp : face f p) (ha : face f a) (hb : face f b)
    (h : dot3 (a-p) (b-p)^2 < sq3 (a-p) * sq3 (b-p)) :
    dot2 (D.place f a - D.place f p) (D.place f b - D.place f p)^2 <
      sq2 (D.place f a - D.place f p) * sq2 (D.place f b - D.place f p) := by
  rw [dot_rigid D ha hp hb hp, D.rigid _ _ _ ha hp, D.rigid _ _ _ hb hp]
  exact h

private theorem vector_rep {a b : V2} (h : dot2 a b ^ 2 < sq2 a * sq2 b) (u : V2) :
    ∃ s t : ℝ, u = s • a + t • b := by
  have hd : Plane.det a b ≠ 0 := by
    intro z
    have e := Plane.gram a b
    rw [z] at e
    linarith
  refine ⟨Plane.det u b / Plane.det a b,Plane.det a u / Plane.det a b,?_⟩
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] <;> field_simp <;> unfold Plane.det <;> ring

private theorem norm_rigid {p a b : V3} (hp : face f p) (ha : face f a) (hb : face f b)
    (s t : ℝ) :
    sq2 (s • (D.place f a - D.place f p) + t • (D.place f b - D.place f p)) =
      sq3 (s • (a-p) + t • (b-p)) := by
  have e2 (u v : V2) : sq2 (s • u + t • v) =
      s^2*sq2 u + t^2*sq2 v + 2*s*t*dot2 u v := by
    simp only [sq2, dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have e3 (u v : V3) : sq3 (s • u + t • v) =
      s^2*sq3 u + t^2*sq3 v + 2*s*t*dot3 u v := by
    simp only [sq3, dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e2, e3, D.rigid _ _ _ ha hp, D.rigid _ _ _ hb hp, dot_rigid D ha hp hb hp]

theorem transfer (h : Width3 (face f) w) :
    ExceedsWidth (D.place f '' {x | face f x}) w := by
  obtain ⟨p,a,b,hp,ha,hb,nd,width⟩ := h
  intro u hu
  obtain ⟨s,t,rfl⟩ := vector_rep (nondegenerate D hp ha hb nd) u
  rw [norm_rigid D hp ha hb] at hu
  obtain ⟨x,y,hx,hy,span⟩ := width s t hu
  refine ⟨D.place f x,⟨x,hx,rfl⟩,D.place f y,⟨y,hy,rfl⟩,?_⟩
  have e2 (a b c : V2) : dot2 (s • a + t • b) c = s*dot2 a c + t*dot2 b c := by
    simp only [dot2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have e3 (a b c : V3) : dot3 (s • a + t • b) c = s*dot3 a c + t*dot3 b c := by
    simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e2, dot_rigid D ha hp hx hy, dot_rigid D hb hp hx hy, ← e3]
  exact span

theorem disjoint {g : F} (h : Width3 (face f) w) (ne : f ≠ g) :
    Disjoint (D.place f '' {x | face f x}) (interior (polygon (face g) (D.place g))) := by
  obtain ⟨p,a,b,hp,ha,hb,nd,_⟩ := h
  have has : (interior (polygon (face f) (D.place f))).Nonempty :=
    ⟨_,inside_interior (s := face f) (g := D.place f)
      ⟨p,a,b,hp,ha,hb,nondegenerate D hp ha hb nd,
       (1:ℝ)/3,(1:ℝ)/3,by norm_num,by norm_num,by norm_num,rfl⟩⟩
  have conv : Convex ℝ (polygon (face f) (D.place f)) := convex_convexHull _ _
  rw [Set.disjoint_left]
  intro x hx hg
  have cl : x ∈ closure (interior (polygon (face f) (D.place f))) := by
    rw [conv.closure_interior_eq_closure_of_nonempty_interior has]
    exact subset_closure (subset_convexHull _ _ hx)
  obtain ⟨z,hz,hf⟩ := mem_closure_iff.mp cl _ isOpen_interior hg
  exact Set.disjoint_left.mp (D.apart f g ne) hf hz

end Width3

namespace Parts

variable {C D S : Type} {face : Face C D S → V3 → Prop}
variable [Fintype C] [Fintype D] (P : Parts face)

structure WidthData (P : Parts face) (H : Bounds face) (θ : ℝ) : Prop where
  pos : 0 < θ
  small : θ ≤ 1/10
  angle : ∀ a ∈ P.ordinary, ∀ d s p, face (.inl a) p → face (.inr (d,s)) p →
    ∃ x y, face (.inr (d,s)) x ∧ face (.inr (d,s)) y ∧
      PanelMetric H.radius θ (sq3 (y-x)) (sq3 (x-p)) (sq3 (y-p))
  localWidth : ∀ a ∈ P.ordinary, ∀ b, P.plate b → ∀ z, face (.inl a) z → face (.inl b) z →
    ∃ w : ℝ, 0 ≤ w ∧ Width3 (face (.inl b)) (w+3*θ*H.radius) ∧
      ∀ d e, d ≠ e → ∀ s t p q,
        face (.inl a) p → face (.inr (d,s)) p → face (.inl a) q → face (.inr (e,t)) q →
          sq3 (p-q) ≤ w^2

omit [Fintype C] in
private theorem adjacent (L : Layout face) {a p : C} (pl : P.plate p)
    (m : a ∈ P.ordinary) (one : P.Only L (L.rep p) a) (same : L.rep a = L.rep p) :
    ∃ b, P.plate b ∧ L.step b a := by
  have path : L.linked p a := by
    have t := L.rep_linked a
    rw [same] at t
    exact (L.rep_linked p).trans (L.linked_rev t)
  have aux (x : C) (path : ReflTransGen L.step p x) :
      L.rep x = L.rep p ∧ (P.plate x ∨ ∃ b, P.plate b ∧ L.step b a) := by
    induction path with
    | refl => exact ⟨rfl,.inl pl⟩
    | @tail u v _ e ih =>
      have eq := (L.rep_eq e).symm.trans ih.1
      refine ⟨eq,?_⟩
      rcases ih.2 with prev|done
      · by_cases next : P.plate v
        · exact Or.inl next
        · have eq' := one v next eq
          exact .inr ⟨u,prev,eq' ▸ e⟩
      · exact Or.inr done
  exact (aux a path).2.resolve_left (fun h => h.1 m)

omit [Fintype C] in
private theorem touch_same (L : Layout face) {a x : C} (one : P.Only L x a)
    {d : D} (h : L.touches x d) :
    L.rep a = x ∧ ∃ s p, face (.inl a) p ∧ face (.inr (d,s)) p ∧
      L.atPt (.inl a) p = L.atPt (.inr (d,s)) p := by
  obtain ⟨b,s,same,p,hp,hd,co⟩ := h
  have notplate : ¬ P.plate b := by
    rintro ⟨out,nl,nr⟩
    exact (P.eligible b d s p hp hd).elim out (fun k => k.elim nl nr)
  obtain rfl := one b notplate same
  exact ⟨same,s,p,hp,hd,co⟩

theorem single_of_width (dev : Development face) (H : Bounds face)
    {θ : ℝ} (data : P.WidthData H θ) :
    P.SingleTest dev.layout := by
  rintro p a hp ma one ⟨d,e,de,hd,he⟩
  obtain ⟨same,s,u,au,du,ud⟩ := P.touch_same dev.layout one hd
  obtain ⟨_,t,v,av,ev,ve⟩ := P.touch_same dev.layout one he
  obtain ⟨b,pb,z,bz,az,join⟩ := P.adjacent dev.layout hp ma one same
  obtain ⟨w,hw,width,span⟩ := data.localWidth a ma b pb z az bz
  obtain ⟨x,y,hx,hy,m⟩ := data.angle a ma d s u au du
  obtain ⟨x',y',hx',hy',m'⟩ := data.angle a ma e t v av ev
  obtain ⟨U,mu⟩ := PanelMarker.of_development dev H.radius_pos data.pos du hx hy m
  obtain ⟨V,mv⟩ := PanelMarker.of_development dev H.radius_pos data.pos ev hx' hy' m'
  change dev.place (.inl a) u = dev.place (.inr (d,s)) u at ud
  change dev.place (.inl a) v = dev.place (.inr (e,t)) v at ve
  rw [← ud] at mu
  rw [← ve] at mv
  have path : dev.layout.linked a b := .single ⟨z,az,bz,join.symm⟩
  refine mu.width_exclusion mv H.radius_pos data.pos data.small ?_
    (dev.apart _ _ (fun eq => de (congrArg Prod.fst (Sum.inr.inj eq))))
    hw ?_ ?_ ?_ (Width3.disjoint dev width (by simp))
      (Width3.disjoint dev width (by simp)) (Width3.transfer dev width)
  · exact dev.layout.group_bound H (a := a) (b := a) .refl av au
  · rw [dev.rigid _ _ _ au av]
    exact span d e de s t u v au du av ev
  · rintro _ ⟨q,hq,rfl⟩
    exact dev.layout.group_bound H path au hq
  · rintro _ ⟨q,hq,rfl⟩
    exact dev.layout.group_bound H path av hq

theorem forced_of_width (dev : Development face) (h : dev.connected)
    (H : Bounds face) (s : S) {θ : ℝ} (data : P.WidthData H θ) :
    ∀ a b, P.plate a → P.plate b → ReflTransGen (P.plateStep dev.layout) a b :=
  P.forced dev h H s (P.single_of_width dev H data)

end Parts
end VertexDecision
