import VertexDecision.OrientedMount

noncomputable section
namespace VertexDecision.Branches
open Flare Filter _root_.Topology Relation
open scoped BigOperators
variable {F : Type} {shape : F → V3 → Prop} {b : ℕ}
section
variable {G : Fin b → Type} {family : ∀ i, G i → V3 → Prop}

theorem oriented_branches (d : ∀ i, Development (family i)) (conn : ∀ i, (d i).connected)
    (p : ∀ i, G i) (A C : Fin b → V3) (W : V3) (r : Fin b → ℝ)
    (pa : ∀ i, family i (p i) (A i)) (pc : ∀ i, family i (p i) (C i))
    (base : ∀ i, LongEdge (C i-A i))
    (left : ∀ i, HighTip (W-A i)) (right : ∀ i, HighTip (W-C i))
    (orient : ∀ i, 0 < ((d i).place (p i) (C i)-(d i).place (p i) (A i)).2)
    (flat : ∀ i, |((d i).place (p i) (C i)-(d i).place (p i) (A i)).1| ≤
      ((d i).place (p i) (C i)-(d i).place (p i) (A i)).2)
    (panel : ∀ i x, family i (p i) x →
      front ((d i).place (p i) (A i)) ((d i).place (p i) (C i)) ((d i).place (p i) x) ≤ 0)
    (rear : ∀ i k, k ≠ p i → ∀ x, family i k x →
      ((d i).place k x).1 < ((d i).place (p i) (A i)).1 ∧
      ((d i).place k x).1 < ((d i).place (p i) (C i)).1)
    (rp : ∀ i, 0 < r i) (far : ∀ i, 20*((b:ℝ)+1)*r i ≤ (W-A i).2.2)
    (size : ∀ i k x, family i k x →
      sq2 ((d i).place k x-(d i).place (p i) (A i)) ≤ (r i)^2) :
    ∃ D : Development (combine (tipped family A C W)), D.connected ∧
      (∀ i, D.place ⟨i,none⟩ W = 0 ∧
        D.place ⟨i,none⟩ (A i) = D.place ⟨i,some (p i)⟩ (A i) ∧
        D.place ⟨i,none⟩ (C i) = D.place ⟨i,some (p i)⟩ (C i)) ∧
      (∀ i k, polygon (tipped family A C W i k) (D.place ⟨i,k⟩) ⊆ Zone i) ∧
      ∃ (o : Fin b → V2) (R : Fin b → Turn),
        (∀ i, 0 < front ((d i).place (p i) (A i)) ((d i).place (p i) (C i)) (o i)) ∧ ∀ i k,
        D.place ⟨i,some k⟩ = (R i).move (o i) ∘ (d i).place k := by
  let a := fun i => (d i).place (p i) (A i)
  let c := fun i => (d i).place (p i) (C i)
  let B := fun i => {z : V2 | ∃ k x, family i k x ∧ (d i).place k x = z}
  have bounded (i : Fin b) : ∀ z ∈ B i, sq2 (z-a i) ≤ (r i)^2 := by
    rintro _ ⟨k,x,h,rfl⟩
    exact size i k x h
  obtain ⟨o,R,atCap,placed⟩ := place_capped A C W a c r B base left right orient flat
    (fun i => (d i).rigid _ _ _ (pc i) (pa i)) rp far bounded
  choose h env using fun i => attach_development (d i) (conn i) (p i) (pa i) (pc i)
    (base i) (left i) (right i) (atCap i) (panel i) (rear i)
  let k : ∀ i, Development (tipped family A C W i) := fun i => (R i).rotate (o i) (h i)
  have tip (i : Fin b) : (k i).place none W = 0 :=
    (congrArg ((R i).move (o i)) (env i).2.2.2.2.1).trans ((R i).base _)
  have near (i : Fin b) (f : G i) :
      (k i).place (some f) = (R i).move (o i) ∘ (d i).place f := by
    change (R i).move (o i) ∘ (h i).place (some f) = _
    rw [(env i).2.1 f]
  have ea (i : Fin b) :
      (k i).place none (A i) = (k i).place (some (p i)) (A i) := by
    rw [near]
    exact congrArg ((R i).move (o i)) (env i).2.2.1
  have ec (i : Fin b) :
      (k i).place none (C i) = (k i).place (some (p i)) (C i) := by
    rw [near]
    exact congrArg ((R i).move (o i)) (env i).2.2.2.1
  have old (i : Fin b) (f : G i) (x : V3) (hx : family i f x) :
      (k i).place (some f) x ∈ Zone i := by
    rw [near]
    exact placed.fits i (Region.body (show (d i).place f x ∈ B i from ⟨f,x,hx,rfl⟩))
  have fit (i : Fin b) (f : Option (G i)) (x : V3) (hx : tipped family A C W i f x) :
      (k i).place f x ∈ Zone i := by
    cases f with
    | some f => exact old i f x hx
    | none =>
      rcases (show x = A i ∨ x = C i ∨ x = W from hx) with rfl|rfl|rfl
      · rw [ea]
        exact old i _ _ (pa i)
      · rw [ec]
        exact old i _ _ (pc i)
      · rw [tip]
        exact zone_origin _
  obtain ⟨D,con,eq⟩ := glue k (fun i => (env i).1) (fun _ => none) W
    (fun _ => Or.inr (Or.inr rfl)) tip Zone zone_convex
    (fun _ _ ne _ hx hy => zone_shared ne hx hy) fit
  refine ⟨D,con,?_,?_,o,R,fun i => (atCap i).outer,?_⟩
  · intro i
    rw [eq,eq]
    exact ⟨tip i,ea i,ec i⟩
  · intro i f
    rw [eq]
    apply convexHull_min _ (zone_convex i)
    rintro _ ⟨x,hx,rfl⟩
    exact fit i f x hx
  · intro i f
    rw [eq,near]


theorem oriented_disk_at [∀ i, Fintype (G i)] (pos : 0 < b)
    (P Q : V3) (A C : Fin b → V3) (f : F) (p : ∀ i, G i)
    (w : ∀ i, G i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2)
    (W : V3) (large : ∀ i, HighTip (W-A i) ∧ HighTip (W-C i) ∧
      20*((b:ℝ)+1)*(1+∑ j, w i j) ≤ (W-A i).2.2)
    (left : HighTip (W-P)) (right : HighTip (W-Q)) :
      ∀ d : Development shape, Ready d f P Q →
      ∀ u : ∀ i, Development (family i), (∀ i, Ready (u i) (p i) (A i) (C i)) →
      ∃ (z : V2) (D : Development (diskShape shape family P Q A C W)),
        D.connected ∧ Attached (d.place f P) (d.place f Q) z (sq3 (W-P)) (sq3 (W-Q)) ∧
        (∀ j, D.place (.inl (some j)) = d.place j) ∧
        D.place (.inl none) P = d.place f P ∧ D.place (.inl none) Q = d.place f Q ∧
        D.place (.inl none) W = z ∧
        (∀ i, D.place (.inr ⟨i,none⟩) W = z ∧
          D.place (.inr ⟨i,none⟩) (A i) = D.place (.inr ⟨i,some (p i)⟩) (A i) ∧
          D.place (.inr ⟨i,none⟩) (C i) = D.place (.inr ⟨i,some (p i)⟩) (C i)) ∧
        (∀ i j x, x ∈ polygon (tipped family A C W i j) (D.place (.inr ⟨i,j⟩)) →
          x-z ∈ Zone i) ∧
        (∀ i, 0 < front (D.place (.inr ⟨i,none⟩) (A i))
          (D.place (.inr ⟨i,none⟩) (C i)) (D.place (.inr ⟨i,none⟩) W)) ∧
        ∃ (o : Fin b → V2) (R : Fin b → Turn), ∀ i j x,
          D.place (.inr ⟨i,some j⟩) x = (R i).move (o i) ((u i).place j x)+z := by
  let r := fun i => 1+∑ j, w i j
  have total (i : Fin b) : 0 ≤ ∑ j, w i j := Finset.sum_nonneg (fun j _ => wp i j)
  have rp (i : Fin b) : 0 < r i := add_pos_of_pos_of_nonneg zero_lt_one (total i)

  intro d de u ready
  have size (i : Fin b) (j : G i) (x : V3) (hx : family i j x) :
      sq2 ((u i).place j x-(u i).place (p i) (A i)) ≤ (r i)^2 :=
    (size_from_diameters (w i) (wp i) (width i) (u i) (ready i).connected
      (ready i).left j x hx).trans ((sq_le_sq₀ (total i) (rp i).le).mpr
        (le_add_of_nonneg_left zero_le_one))
  obtain ⟨k,kc,tips,fits,o,R,outside,old⟩ := oriented_branches u (fun i => (ready i).connected)
    p A C W r (fun i => (ready i).left) (fun i => (ready i).right)
    (fun i => (ready i).long) (fun i => (large i).1) (fun i => (large i).2.1)
    (fun i => (ready i).orient) (fun i => (ready i).flat) (fun i => (ready i).panel)
    (fun i => (ready i).rear) rp (fun i => (large i).2.2) size
  let i₀ : Fin b := ⟨0,pos⟩
  have forward (j : Σ i, Option (G i)) (x : V2)
      (hx : x ∈ polygon (combine (tipped family A C W) j) (k.place j)) (h : x.1 ≤ 0) :
      x = 0 := by
    by_contra ne
    exact (zone_forward (fits j.1 j.2 hx) ne).not_ge h
  obtain ⟨z,D,h,cap,preserve,first,last,top,shift⟩ :=
    attach_incoming d k de.connected kc f ⟨i₀,none⟩ de.left de.right de.long
      left right de.orient de.flat de.panel de.ends de.rear
      (Or.inr (Or.inr rfl)) (tips i₀).1 forward
  refine ⟨z,D,h,cap,preserve,first,last,top,?_,?_,?_,o,R,?_⟩
  · intro i
    simp only [shift,(tips i).1,(tips i).2.1,(tips i).2.2,zero_add, and_self]
  · intro i j x hx
    let I : Turn := ⟨1,0,by norm_num⟩
    have eq (y : V2) : I.move (-z) y = y+z := by
      simp [Turn.move,Turn.act,I]
      rfl
    have tr : D.place (.inr ⟨i,j⟩) = I.move (-z) ∘ k.place ⟨i,j⟩ := by
      funext y
      rw [shift,Function.comp_apply,eq]
    rw [tr,I.polygons] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [eq,add_sub_cancel_right]
    exact fits i j hy
  · intro i
    simp only [shift,(tips i).1,(tips i).2.1,(tips i).2.2,old,Function.comp_apply]
    have t := turn_shift_front (R i) (o i) z ((u i).place (p i) (A i))
      ((u i).place (p i) (C i)) (o i)
    rw [(R i).base] at t
    rw [t]
    exact outside i
  · intro i j x
    rw [shift,old]
    rfl

end

variable {k : ℕ} {I : Fin k → Type} {family : ∀ i, I i → V3 → Prop}
  [∀ i, Fintype (I i)] {P A C : V3} {a c : V2} {L ε : ℝ} {f : F}

def FaceRule.acceptSide (T : FaceRule) (S : V3 → Prop) (A C : V3) :=
  ∀ g : V3 → V2, (∀ x y, S x → S y → sq2 (g x-g y) = sq3 (x-y)) →
    (∀ x, S x → front (g A) (g C) (g x) ≤ 0) → T.allow S g

def FaceRule.acceptCap (T : FaceRule) (A C W : V3) :=
  ∀ g : V3 → V2, 0 < front (g A) (g C) (g W) → T.allow (triangle A C W) g

theorem panel_follow {T : FaceRule} {d : Development shape} {u : Development (addFace shape P A C)}
    (ready : Ready u none A C) (ext : Extended d u some)
    (take : T.acceptSide (triangle P A C) A C) (ok : Follows T d) : Follows T u := by
  rintro (_|j)
  · exact take _ (u.rigid none) ready.panel
  rw [ext.old,ext.faces]
  exact ok j

theorem mount_side_oriented (pos : 0 < k) (B E : Fin k → V3) (p : ∀ i, I i)
    (w : ∀ i, I i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2)
    (panel : FlatPanel P A C L ε a c)
    (W : V3) (large : ∀ i, HighTip (W-B i) ∧ HighTip (W-E i) ∧
      20*((k:ℝ)+1)*(1+∑ j, w i j) ≤ (W-B i).2.2)
    (left : HighTip (W-A)) (right : HighTip (W-C))
    (d : Development shape) (back : Backed d f P L ε)
    (u : ∀ i, Development (family i)) (ready : ∀ i, Ready (u i) (p i) (B i) (E i))
    (T : FaceRule) (take : T.acceptSide (triangle P A C) A C)
    (incoming : T.acceptCap A C W) (outgoing : ∀ i, T.acceptCap (B i) (E i) W) :
    ∃ D : Development (diskShape (addFace shape P A C) family A C B E W),
      Extended d D ((Sum.inl ∘ some) ∘ some) ∧
      (∀ i, Carries (u i) D) ∧
      Mounted D (shape f) P A C W (fun i => family i (p i)) B E ∧
      (Follows T d → (∀ i, Follows T (u i)) → Follows T D) := by
  obtain ⟨y,h,ext,zero,l,r⟩ := panel_extended back panel
  obtain ⟨z,D,con,cap,eq,first,last,top,tips,fit,outside,o,R,move⟩ :=
    oriented_disk_at pos A C B E none p w wp width W large left right y h u ready
  have lt : 0 ≤ (y.place none A).1 := by rw [l]; exact panel.pos.le
  have rt : 0 ≤ (y.place none C).1 := by rw [r,panel.vertical]; exact panel.pos.le
  have zp : 0 ≤ z.1 := lt.trans cap.beyond₁.le
  have more : Extended y D (Sum.inl ∘ some) := by
    refine ⟨con,fun _ => rfl,eq,?_⟩
    rintro ((_ | j)|⟨i,j⟩)
    · right
      rintro x (rfl|rfl|rfl)
      · rw [first]; exact lt
      · rw [last]; exact rt
      · rw [top]; exact zp
    · exact .inl ⟨j,rfl⟩
    · right
      intro x hx
      have v := fit i j _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)
      exact zp.trans (sub_nonneg.mp v.1)
  refine ⟨D,ext.then more,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    exact Carries.of_map (fun j => Sum.inr ⟨i,some j⟩)
      (fun x => (R i).move (o i) x + z) (fun _ => rfl) (move i)
  · exact more.carries ⟨some f,none,rfl,rfl,back.joint,.inl rfl,
      (congrFun (ext.old f) P).trans (back.atOrigin.trans zero.symm)⟩
  · exact ⟨⟨.inl (some none),.inl none,rfl,rfl,.inr (.inl rfl),.inl rfl,
      (congrFun (eq none) A).trans first.symm⟩,
      ⟨.inl (some none),.inl none,rfl,rfl,.inr (.inr rfl),.inr (.inl rfl),
      (congrFun (eq none) C).trans last.symm⟩⟩
  · intro i
    exact ⟨⟨.inr ⟨i,some (p i)⟩,.inr ⟨i,none⟩,rfl,rfl,(ready i).left,.inl rfl,
      (tips i).2.1.symm⟩,
      ⟨.inr ⟨i,some (p i)⟩,.inr ⟨i,none⟩,rfl,rfl,(ready i).right,.inr (.inl rfl),
      (tips i).2.2.symm⟩⟩
  · exact fun i => ⟨.inl none,.inr ⟨i,none⟩,rfl,rfl,.inr (.inr rfl),.inr (.inr rfl),
      top.trans (tips i).1.symm⟩
  · exact fun i j => ⟨.inr ⟨i,none⟩,.inr ⟨j,none⟩,rfl,rfl,.inr (.inr rfl),.inr (.inr rfl),
      (tips i).1.trans (tips j).1.symm⟩

  · intro ok children
    have initial := panel_follow h ext take ok
    rintro ((_ | j)|⟨i,_ | j⟩)
    · apply incoming
      rw [first,last,top]
      exact cap.outer
    · rw [eq]
      exact initial j
    · exact outgoing i _ (outside i)
    · have trans : D.place (.inr ⟨i,some j⟩) =
          fun x => (R i).move (o i) ((u i).place j x) + z := funext (move i j)
      rw [trans]
      exact T.motion (children i j) (R i) (o i) z

end VertexDecision.Branches
