import VertexDecision.HeightRoot

noncomputable section
namespace VertexDecision.Branches
open Flare

abbrev PatternOfContacts := (V3 → Prop) → (V3 → Prop) → V3 → Prop

variable {F G H : Type} {shape : F → V3 → Prop} {other : G → V3 → Prop}
    {more : H → V3 → Prop} {s t : V3 → Prop} {x : V3}

def Kept (d : Development shape) (s t : V3 → Prop) (x : V3) :=
  ∃ i j, shape i = s ∧ shape j = t ∧ s x ∧ t x ∧ d.place i x = d.place j x

def Carries (d : Development shape) (v : Development other) :=
  ∀ ⦃s t x⦄, Kept d s t x → Kept v s t x

variable {d : Development shape} {v : Development other} {h : Development more}

theorem Kept.symm (k : Kept d s t x) : Kept d t s x := by
  obtain ⟨i,j,a,b,l,r,e⟩ := k
  exact ⟨j,i,b,a,r,l,e.symm⟩

theorem Kept.eq {i j : F} (k : Kept d (shape i) (shape j) x)
    (inj : Function.Injective shape) : d.place i x = d.place j x := by
  obtain ⟨a,b,ai,bj,_,_,h⟩ := k
  rwa [← inj ai,← inj bj]

theorem Carries.trans (a : Carries d v) (b : Carries v h) : Carries d h :=
  fun _ _ _ z => b (a z)

theorem Carries.of_map (f : F → G) (p : V2 → V2)
    (k : ∀ i, other (f i) = shape i)
    (l : ∀ i x, v.place (f i) x = p (d.place i x)) :
    Carries d v := by
  rintro s t x ⟨i,j,a,b,m,n,e⟩
  exact ⟨f i,f j,(k i).trans a,(k j).trans b,m,n,by rw [l,l,e]⟩

theorem Extended.carries {f : F → G} (e : Extended d v f) : Carries d v :=
  Carries.of_map f id e.faces (fun i x => congrFun (e.old i) x)

theorem Turn.carries (R : Turn) (a : V2) (d : Development shape) :
    Carries d (R.rotate a d) :=
  Carries.of_map id (R.move a) (fun _ => rfl) (fun _ _ => rfl)

variable {k : ℕ} {I : Fin k → Type} {family : ∀ i, I i → V3 → Prop}
  [∀ i, Fintype (I i)] {P A C : V3} {a c : V2} {L ε : ℝ} {f : F}

structure Mounted (D : Development other) (wall : V3 → Prop) (P A C W : V3)
    (side : Fin k → V3 → Prop) (B E : Fin k → V3) : Prop where
  joint : Kept D wall (triangle P A C) P
  incoming : Kept D (triangle P A C) (triangle A C W) A ∧
    Kept D (triangle P A C) (triangle A C W) C
  ends : ∀ i, Kept D (side i) (triangle (B i) (E i) W) (B i) ∧
    Kept D (side i) (triangle (B i) (E i) W) (E i)
  hub : ∀ i, Kept D (triangle A C W) (triangle (B i) (E i) W) W
  tips : ∀ i j, Kept D (triangle (B i) (E i) W) (triangle (B j) (E j) W) W

theorem mount_side_kept (pos : 0 < k) (B E : Fin k → V3) (p : ∀ i, I i)
    (w : ∀ i, I i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2)
    (panel : FlatPanel P A C L ε a c)
    (W : V3) (large : ∀ i, HighTip (W-B i) ∧ HighTip (W-E i) ∧
      20*((k:ℝ)+1)*(1+∑ j, w i j) ≤ (W-B i).2.2)
    (left : HighTip (W-A)) (right : HighTip (W-C))
    (d : Development shape) (back : Backed d f P L ε)
    (u : ∀ i, Development (family i)) (ready : ∀ i, Ready (u i) (p i) (B i) (E i)) :
    ∃ D : Development (diskShape (addFace shape P A C) family A C B E W),
      Extended d D ((Sum.inl ∘ some) ∘ some) ∧
      (∀ i, Carries (u i) D) ∧
      Mounted D (shape f) P A C W (fun i => family i (p i)) B E := by
  obtain ⟨y,h,ext,zero,l,r⟩ := panel_extended back panel
  obtain ⟨z,D,con,cap,eq,first,last,top,tips,fit,o,R,move⟩ :=
    mount_disk_at pos A C B E none p w wp width W large left right y h u ready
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
  refine ⟨D,ext.then more,?_,?_,?_,?_,?_,?_⟩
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

end VertexDecision.Branches
