import VertexDecision.PanelMount

noncomputable section
namespace VertexDecision.Branches
open Flare

def half : Turn := ⟨-1,0,by norm_num⟩

theorem half_move (q x : V2) : half.move q x = q-x := by
  apply Prod.ext <;> simp [half,Turn.move,Turn.act]

theorem half_twice (q x : V2) : half.move q (half.move q x) = x := by
  rw [half_move,half_move,sub_sub_cancel]

private theorem positive {n : V2} (nz : n ≠ 0) : 0 < sq2 n := by
  apply lt_of_le_of_ne (Plane.sq_nonneg n)
  intro eq
  have z : n.1^2+n.2^2 = 0 := by simpa only [sq2,dot2,pow_two] using eq.symm
  have x : n.1^2 = 0 := by linarith only [z,sq_nonneg n.1,sq_nonneg n.2]
  have y : n.2^2 = 0 := by linarith only [z,sq_nonneg n.1,sq_nonneg n.2]
  exact nz (Prod.ext (sq_eq_zero_iff.mp x) (sq_eq_zero_iff.mp y))

private theorem turn_for {n : V2} (nz : n ≠ 0) :
    ∃ (R : Turn) (h : ℝ), 0 < h ∧
      ∀ x, h*(R.act x).1 = dot2 n x ∧ h*(R.act x).2 = Plane.det n x := by
  let h := Real.sqrt (sq2 n)
  have hp : 0 < h := Real.sqrt_pos.mpr (positive nz)
  have hs : h^2 = sq2 n := Real.sq_sqrt (positive nz).le
  have unit : (n.1/h)^2+(-n.2/h)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,div_eq_one_iff_eq (by positivity),hs]
    simp [sq2,dot2,pow_two]
  refine ⟨⟨n.1/h,-n.2/h,unit⟩,h,hp,?_⟩
  intro x
  constructor <;> simp only [Turn.act,dot2,Plane.det] <;> field_simp <;> ring

variable {ε L : ℝ}

theorem align_supports {S : Set V2} {p q : V2} (h : Cell.Almost S p q ε) :
    ∃ (R : Turn) (t : ℝ), |t| ≤ ε ∧
      ∀ x ∈ S, (R.move p x).1 ≤ 0 ∧ slope t (half.move (R.move p q) (R.move p x)) ≤ 0 := by
  obtain ⟨n,m,hn,hm,neg,bound⟩ := h
  obtain ⟨R,r,rp,act⟩ := turn_for hn.2.1
  let t := Plane.det n m / dot2 n m
  have small : |t| ≤ ε := by
    rw [show t = _ from rfl,abs_div,abs_of_neg neg]
    exact (div_le_iff₀ (neg_pos.mpr neg)).mpr bound
  refine ⟨R,t,small,?_⟩
  intro x hx
  constructor
  · apply nonpos_of_mul_nonpos_right _ rp
    rw [Turn.move,(act _).1]
    have u := hn.2.2 x hx
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at u ⊢
    linarith only [u]
  · rw [half_move,R.diff]
    have eq : dot2 n m * (r*slope t (R.act (q-x))) = sq2 n * dot2 m (q-x) := by
      rw [slope,mul_add,mul_left_comm r t,(act _).1,(act _).2,mul_add,← mul_assoc,
        show dot2 n m*t = Plane.det n m by unfold t; exact mul_div_cancel₀ _ neg.ne]
      simp only [sq2,dot2,Plane.det]
      ring
    have u : 0 ≤ dot2 m (q-x) := by
      have v := hm.2.2 x hx
      simp only [dot2,Prod.fst_sub,Prod.snd_sub] at v ⊢
      linarith only [v]
    by_contra! bad
    exact (mul_neg_of_neg_of_pos neg (mul_pos rp bad)).not_ge
      (eq.symm ▸ mul_nonneg (Plane.sq_nonneg _) u)

variable {F : Type} {shape : F → V3 → Prop} {P Q : V3} {f g : F}

def points (d : Development shape) : Set V2 :=
  {z | ∃ i x, shape i x ∧ d.place i x = z}

structure Both (d : Development shape) (f g : F) (P Q : V3) (L ε : ℝ) : Prop where
  first : Backed d f P L ε
  second : Backed (half.rotate (d.place g Q) d) g Q L ε
  separated : (d.place g Q).1 ≤ 0

theorem orient_filler (d : Development shape) (conn : d.connected)
    (fp : shape f P) (gq : shape g Q)
    (support : Cell.Almost (points d) (d.place f P) (d.place g Q) ε)
    (lp : 0 < L)
    (diameter : ∀ i x, shape i x → sq2 (d.place i x-d.place g Q) ≤ (L/2)^2) :
    ∃ R : Turn, Both (R.rotate (d.place f P) d) f g P Q L ε := by
  obtain ⟨R,t,small,aligned⟩ := align_supports support
  let p := d.place f P
  let u := R.rotate p d
  let q := u.place g Q
  let v := half.rotate q u
  have first (i : F) (x : V3) (hx : shape i x) : (u.place i x).1 ≤ 0 :=
    (aligned _ ⟨i,x,hx,rfl⟩).1
  have second (i : F) (x : V3) (hx : shape i x) : slope t (v.place i x) ≤ 0 :=
    (aligned _ ⟨i,x,hx,rfl⟩).2
  have width (i : F) (x : V3) (hx : shape i x) : (v.place i x).1 ≤ L/2 := by
    have size : sq2 (v.place i x) ≤ (L/2)^2 := by
      change sq2 (half.move q (u.place i x)) ≤ _
      rw [Turn.move,half.length]
      change sq2 (R.move p (d.place i x)-R.move p (d.place g Q)) ≤ _
      rw [R.rigid]
      exact diameter i x hx
    apply (le_abs_self _).trans
    apply abs_le_of_sq_le_sq _ (by positivity)
    simp only [sq2,dot2] at size
    linarith only [size,sq_nonneg (v.place i x).2]
  refine ⟨R,⟨conn,fp,R.base p,fun i x hx => (first i x hx).trans (half_pos lp).le,?_⟩,
    ⟨conn,gq,half.base q,width,fun i => ⟨t,small,second i⟩⟩,first _ _ gq⟩
  intro i
  refine ⟨0,by rw [abs_zero]; exact (abs_nonneg _).trans small,?_⟩
  intro x hx
  change slope 0 (u.place i x) ≤ _
  simpa [slope] using first i x hx

variable {G : Type} {other : G → V3 → Prop} {A B C E : V3}
  {a b c e : V2} {d : Development shape}

structure Extended (d : Development shape) (u : Development other) (inc : F → G) : Prop where
  connected : u.connected
  faces : ∀ i, other (inc i) = shape i
  old : ∀ i, u.place (inc i) = d.place i
  added : ∀ j, (∃ i, j = inc i) ∨ ∀ x, other j x → 0 ≤ (u.place j x).1

theorem Extended.then {H : Type} {more : H → V3 → Prop}
    {u : Development other} {v : Development more} {inc : F → G} {next : G → H}
    (h : Extended d u inc) (k : Extended u v next) : Extended d v (next ∘ inc) := by
  refine ⟨k.connected,fun i => (k.faces _).trans (h.faces _),fun i => (k.old _).trans (h.old _),?_⟩
  intro j
  rcases k.added j with ⟨i,rfl⟩|hit
  · rcases h.added i with ⟨a,rfl⟩|hit
    · exact .inl ⟨a,rfl⟩
    · right
      rw [k.faces,k.old]
      exact hit
  · exact Or.inr hit

theorem Both.across {u : Development other} {inc : F → G} (pair : Both d f g P Q L ε)
    (ext : Extended d u inc) :
    Backed (half.rotate (d.place g Q) u) (inc g) Q L ε := by
  let q := d.place g Q
  let v := half.rotate q u
  have low (i : G) (x : V3) (pos : 0 ≤ (u.place i x).1) : (v.place i x).1 ≤ 0 := by
    change (half.move q (u.place i x)).1 ≤ 0
    rw [half_move,Prod.fst_sub]
    exact sub_nonpos.mpr (pair.separated.trans pos)
  have old (i : F) : v.place (inc i) = (half.rotate q d).place i := by
    change half.move q ∘ u.place (inc i) = half.move q ∘ d.place i
    rw [ext.old]
  have small : 0 ≤ ε := by
    obtain ⟨t,ht,_⟩ := pair.first.supports f
    exact (abs_nonneg t).trans ht
  refine ⟨ext.connected,?_,?_,?_,?_⟩
  · rw [ext.faces]
    exact pair.second.joint
  · exact (congrFun (old g) Q).trans pair.second.atOrigin
  · intro j x hx
    change (v.place j x).1 ≤ _
    rcases ext.added j with ⟨i,rfl⟩|h
    · rw [old]
      rw [ext.faces] at hx
      exact pair.second.span _ _ hx
    exact (low j x (h x hx)).trans (by
      have z := pair.first.span f P pair.first.joint
      rw [pair.first.atOrigin] at z
      exact z)
  · intro j
    change ∃ t, |t| ≤ ε ∧ ∀ x, other j x → slope t (v.place j x) ≤ 0
    rcases ext.added j with ⟨i,rfl⟩|h
    · rw [ext.faces,old]
      exact pair.second.supports i
    exact ⟨0,by simpa using small,fun x hx => by simpa [slope] using low j x (h x hx)⟩

theorem panel_positive {u : Development (addFace shape P A C)}
    (h : FlatPanel P A C L ε a c)
    (atP : u.place none P = 0) (atA : u.place none A = a) (atC : u.place none C = c) :
    ∀ x, addFace shape P A C none x → 0 ≤ (u.place none x).1 := by
  rintro x (rfl|rfl|rfl)
  · rw [atP]
    exact le_rfl
  · rw [atA]
    exact h.pos.le
  · rw [atC,h.vertical]
    exact h.pos.le

theorem panel_extended (back : Backed d f P L ε) (h : FlatPanel P A C L ε a c) :
    ∃ u : Development (addFace shape P A C),
      Ready u none A C ∧ Extended d u some ∧
      u.place none P = 0 ∧ u.place none A = a ∧ u.place none C = c := by
  obtain ⟨u,ready,old,z,l,r⟩ := add_panel back h
  refine ⟨u,ready,⟨ready.connected,fun _ => rfl,old,?_⟩,z,l,r⟩
  rintro (_|i)
  · exact Or.inr (panel_positive h z l r)
  · exact Or.inl ⟨i,rfl⟩

theorem restore_ready {u : Development other} {inc : F → G} {q : V2}
    (r : Ready d f A C)
    (low : q.1 < (d.place f A).1 ∧ q.1 < (d.place f C).1)
    (ext : Extended (half.rotate q d) u inc) :
    Ready (half.rotate q u) (inc f) A C := by
  let v := half.rotate q u
  have old (i : F) : v.place (inc i) = d.place i := by
    funext x
    change half.move q (u.place (inc i) x) = _
    rw [ext.old]
    exact half_twice _ _
  change Ready v _ _ _
  refine ⟨ext.connected,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ext.faces]
    exact r.left
  · rw [ext.faces]
    exact r.right
  · exact r.long
  · rw [old]
    exact r.orient
  · rw [old]
    exact r.flat
  · rw [ext.faces,old]
    exact r.panel
  · rw [ext.faces,old]
    exact r.ends
  · intro j ne x hx
    rw [old]
    rcases ext.added j with ⟨i,rfl⟩|h
    · rw [old]
      rw [ext.faces] at hx
      exact r.rear i (fun e => ne (congrArg inc e)) x hx
    change (half.move q (u.place j x)).1 < _ ∧ (half.move q (u.place j x)).1 < _
    rw [half_move,Prod.fst_sub]
    exact ⟨(sub_le_self _ (h x hx)).trans_lt low.1,(sub_le_self _ (h x hx)).trans_lt low.2⟩

theorem two_panels (pair : Both d f g P Q L ε)
    (first : FlatPanel P A C L ε a c) (second : FlatPanel Q B E L ε b e) :
    ∃ D : Development (addFace (addFace shape P A C) Q B E),
      Ready D none B E ∧ Ready (half.rotate (d.place g Q) D) (some none) A C ∧
      (∀ i, D.place (some (some i)) = half.move (d.place g Q) ∘ d.place i) ∧
      D.place none Q = D.place (some (some g)) Q ∧
      D.place (some none) P = D.place (some (some f)) P := by
  obtain ⟨u,ready,ext,z,l,r⟩ := panel_extended pair.first first
  obtain ⟨v,rv,ext',z',_,_⟩ := panel_extended (pair.across ext) second
  let q := d.place g Q
  have old (i : Option F) : v.place (some i) = half.move q ∘ u.place i := ext'.old i
  have low : q.1 < (u.place none A).1 ∧ q.1 < (u.place none C).1 := by
    rw [l,r,first.vertical]
    exact ⟨pair.separated.trans_lt first.pos,pair.separated.trans_lt first.pos⟩
  refine ⟨v,rv,restore_ready ready low ext',?_,?_,?_⟩
  · intro i
    rw [old,ext.old]
  · rw [old,ext.old,z',Function.comp_apply]
    exact (half.base q).symm
  · rw [old,old,ext.old,Function.comp_apply,Function.comp_apply,z,pair.first.atOrigin]

open Filter

section
variable {k : ℕ} {H : Fin k → Type} {family : ∀ i, H i → V3 → Prop}
  [∀ i, Fintype (H i)]

theorem extend_disk_at (pos : 0 < k) (P Q : V3) (A C : Fin k → V3) (f : F)
    (p : ∀ i, H i) (w : ∀ i, H i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2)
    (W : V3) (large : ∀ i, HighTip (W-A i) ∧ HighTip (W-C i) ∧
      20*((k:ℝ)+1)*(1+∑ j, w i j) ≤ (W-A i).2.2)
    (left : HighTip (W-P)) (right : HighTip (W-Q)) :
      ∀ d : Development shape, Ready d f P Q →
      0 ≤ (d.place f P).1 → 0 ≤ (d.place f Q).1 →
      ∀ u : ∀ i, Development (family i), (∀ i, Ready (u i) (p i) (A i) (C i)) →
      ∃ D : Development (diskShape shape family P Q A C W),
        Extended d D (Sum.inl ∘ some) ∧
        D.place (.inl none) P = d.place f P ∧ D.place (.inl none) Q = d.place f Q ∧
        ∀ i, D.place (.inr ⟨i,none⟩) W = D.place (.inl none) W ∧
          D.place (.inr ⟨i,none⟩) (A i) = D.place (.inr ⟨i,some (p i)⟩) (A i) ∧
          D.place (.inr ⟨i,none⟩) (C i) = D.place (.inr ⟨i,some (p i)⟩) (C i) := by
  have wide := mount_disk_at (shape := shape) pos P Q A C f p w wp width W large left right
  intro d ready lt rt u inputs
  obtain ⟨z,D,con,cap,eq,first,last,top,tips,fit,_⟩ := wide d ready u inputs
  have zp : 0 ≤ z.1 := lt.trans cap.beyond₁.le
  refine ⟨D,⟨con,fun _ => rfl,eq,?_⟩,first,last,?_⟩
  · rintro ((_ | j)|⟨i,j⟩)
    · right
      rintro x (rfl|rfl|rfl)
      · rw [first]
        exact lt
      · rw [last]
        exact rt
      · rw [top]
        exact zp
    · exact .inl ⟨j,rfl⟩
    · right
      intro x hx
      have v := fit i j _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)
      exact zp.trans (sub_nonneg.mp v.1)
  · rw [top]
    exact tips

theorem extend_disk (pos : 0 < k) (O P Q : V3) (A C : Fin k → V3) (f : F)
    (p : ∀ i, H i) (w : ∀ i, H i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2) :
    ∀ᶠ T : ℝ in atTop, ∀ W, Tall O W T →
      ∀ d : Development shape, Ready d f P Q →
      0 ≤ (d.place f P).1 → 0 ≤ (d.place f Q).1 →
      ∀ u : ∀ i, Development (family i), (∀ i, Ready (u i) (p i) (A i) (C i)) →
      ∃ D : Development (diskShape shape family P Q A C W),
        Extended d D (Sum.inl ∘ some) ∧
        D.place (.inl none) P = d.place f P ∧ D.place (.inl none) Q = d.place f Q ∧
        ∀ i, D.place (.inr ⟨i,none⟩) W = D.place (.inl none) W ∧
          D.place (.inr ⟨i,none⟩) (A i) = D.place (.inr ⟨i,some (p i)⟩) (A i) ∧
          D.place (.inr ⟨i,none⟩) (C i) = D.place (.inr ⟨i,some (p i)⟩) (C i) := by
  filter_upwards [uniform_height O A C (fun i => 1+∑ j, w i j),
    high_enough O P,high_enough O Q] with T large left right
  intro W tall
  exact extend_disk_at pos P Q A C f p w wp width W (large W tall)
    (left W tall).1 (right W tall).1

theorem mount_side_at (pos : 0 < k) (A' C' : Fin k → V3) (p : ∀ i, H i)
    (w : ∀ i, H i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2)
    (panel : FlatPanel P A C L ε a c)
    (W : V3) (large : ∀ i, HighTip (W-A' i) ∧ HighTip (W-C' i) ∧
      20*((k:ℝ)+1)*(1+∑ j, w i j) ≤ (W-A' i).2.2)
    (left : HighTip (W-A)) (right : HighTip (W-C)) :
      ∀ d : Development shape, Backed d f P L ε →
      ∀ u : ∀ i, Development (family i), (∀ i, Ready (u i) (p i) (A' i) (C' i)) →
      ∃ D : Development (diskShape (addFace shape P A C) family A C A' C' W),
        Extended d D ((Sum.inl ∘ some) ∘ some) ∧
        D.place (.inl (some none)) P = d.place f P ∧
        D.place (.inl none) A = a ∧ D.place (.inl none) C = c := by
  have wide := extend_disk_at (shape := addFace shape P A C) pos A C A' C' none p w wp width
    W large left right
  intro d back u ready
  obtain ⟨v,h,ext,z,l,r⟩ := panel_extended back panel
  have left : 0 ≤ (v.place none A).1 := by rw [l]; exact panel.pos.le
  have right : 0 ≤ (v.place none C).1 := by rw [r,panel.vertical]; exact panel.pos.le
  obtain ⟨D,ext',first,last,_⟩ := wide v h left right u ready
  refine ⟨D,ext.then ext',?_,first.trans l,last.trans r⟩
  exact (congrFun (ext'.old none) P).trans (z.trans back.atOrigin.symm)

theorem mount_side (pos : 0 < k) (O : V3) (A' C' : Fin k → V3) (p : ∀ i, H i)
    (w : ∀ i, H i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2)
    (panel : FlatPanel P A C L ε a c) :
    ∀ᶠ T : ℝ in atTop, ∀ W, Tall O W T →
      ∀ d : Development shape, Backed d f P L ε →
      ∀ u : ∀ i, Development (family i), (∀ i, Ready (u i) (p i) (A' i) (C' i)) →
      ∃ D : Development (diskShape (addFace shape P A C) family A C A' C' W),
        Extended d D ((Sum.inl ∘ some) ∘ some) ∧
        D.place (.inl (some none)) P = d.place f P ∧
        D.place (.inl none) A = a ∧ D.place (.inl none) C = c := by
  filter_upwards [uniform_height O A' C' (fun i => 1+∑ j, w i j),
    high_enough O A,high_enough O C] with T large left right
  intro W tall
  exact mount_side_at pos A' C' p w wp width panel W (large W tall)
    (left W tall).1 (right W tall).1

theorem preserve_other_side (pos : 0 < k) (O : V3) (A' C' : Fin k → V3) (p : ∀ i, H i)
    (w : ∀ i, H i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2)
    (panel : FlatPanel P A C L ε a c) :
    ∀ᶠ T : ℝ in atTop, ∀ W, Tall O W T →
      ∀ d : Development shape, Both d f g P Q L ε →
      ∀ u : ∀ i, Development (family i), (∀ i, Ready (u i) (p i) (A' i) (C' i)) →
      ∃ D : Development (diskShape (addFace shape P A C) family A C A' C' W),
        Extended d D ((Sum.inl ∘ some) ∘ some) ∧
        Backed (half.rotate (d.place g Q) D) (.inl (some (some g))) Q L ε := by
  filter_upwards [mount_side (shape := shape) (f := f) pos O A' C' p w wp width panel] with T wide
  intro W tall d pair u ready
  obtain ⟨D,ext,_⟩ := wide W tall d pair.first u ready
  exact ⟨D,ext,pair.across ext⟩

end
def oneFace (s : V3 → Prop) (_ : Unit) := s

def single (s : V3 → Prop) (g : V3 → V2)
    (rigid : ∀ x y, s x → s y → sq2 (g x-g y) = sq3 (x-y)) :
    Development (oneFace s) where
  place _ := g
  rigid _ := rigid
  apart _ _ ne := (ne (Subsingleton.elim _ _)).elim
  retained _ _ := False
  contact _ _ h := h.elim

theorem single_connected (s : V3 → Prop) (g : V3 → V2)
    (rigid : ∀ x y, s x → s y → sq2 (g x-g y) = sq3 (x-y)) :
    (single s g rigid).connected := by
  rintro ⟨⟩ ⟨⟩
  exact .refl

theorem unused_panel (s : V3 → Prop) (g : V3 → V2)
    (rigid : ∀ x y, s x → s y → sq2 (g x-g y) = sq3 (x-y))
    (ha : s A) (hc : s C) (long : LongEdge (C-A))
    (support : ∀ x, s x → front (g A) (g C) (g x) ≤ 0) :
    ∃ R : Turn, Ready (R.rotate (g A) (single s g rigid)) () A C := by
  let e := g C-g A
  let n : V2 := (e.2,-e.1)
  have ep : 0 < sq2 e := (sq_pos_of_pos long.nonzero).trans_le
    ((sq3_x _).trans_eq (rigid C A hc ha).symm)
  have np : n ≠ 0 := by
    intro eq
    have x : e.2 = 0 := congrArg Prod.fst eq
    have y : -e.1 = 0 := congrArg Prod.snd eq
    simp [sq2,dot2,x,neg_eq_zero.mp y] at ep
  obtain ⟨R,r,rp,act⟩ := turn_for np
  have x0 : (R.act e).1 = 0 := by
    apply (mul_eq_zero.mp (show r*(R.act e).1 = 0 by
      rw [(act _).1]
      simp [n,dot2,mul_comm])).resolve_left rp.ne'
  have y0 : 0 < (R.act e).2 := by
    apply pos_of_mul_pos_right _ rp.le
    rw [(act _).2,show Plane.det n e = sq2 e by simp [n,Plane.det,sq2,dot2]; ring]
    exact ep
  let d := R.rotate (g A) (single s g rigid)
  have edge : d.place () C-d.place () A = R.act e := R.diff _ _ _
  refine ⟨R,?_⟩
  change Ready d () A C
  refine ⟨single_connected s g rigid,ha,hc,long,?_,?_,?_,?_,?_⟩
  · rw [edge]
    exact y0
  · rw [edge,x0,abs_zero]
    exact y0.le
  · intro x hx
    exact (R.oriented (g A) (g A) (g x) (g C)).le.trans (support x hx)
  · intro x hx
    left
    change (R.act (g x-g A)).1 ≤ (R.move (g A) (g A)).1
    rw [R.base]
    apply nonpos_of_mul_nonpos_right _ rp
    rw [(act _).1]
    have cmp := support x hx
    change Plane.det (g x-g A) e ≤ 0 at cmp
    simp only [dot2,n,Plane.det] at cmp ⊢
    linarith only [cmp]
  · intro j ne
    exact (ne (Subsingleton.elim _ _)).elim

def flipPoint (x : V2) : V2 := (x.1,-x.2)

theorem FlatPanel.swap (h : FlatPanel P A C L ε a c) :
    FlatPanel P C A L ε (flipPoint c) (flipPoint a) := by
  have long : LongEdge (A-C) := by
    rw [← neg_sub C A]
    constructor
    · simpa only [Prod.fst_neg,Prod.snd_neg,abs_neg] using h.long.nonzero
    · simpa only [Prod.fst_neg,Prod.snd_neg,abs_neg] using h.long.transverse
    · simpa only [Prod.fst_neg,Prod.snd_neg,abs_neg] using h.long.vertical
  refine ⟨long,h.rise.trans_eq h.vertical.symm,h.positive,h.vertical.symm,neg_lt_neg h.upper,
    ?_,?_,?_,?_⟩
  · simpa [sq2,dot2,flipPoint] using h.right
  · simpa [sq2,dot2,flipPoint] using h.left
  · have eq := h.base
    simp only [sq2,dot2,sq3,dot3,Prod.fst_sub,Prod.snd_sub,flipPoint] at eq ⊢
    linarith only [eq]
  · intro t ht
    obtain ⟨u,v⟩ := h.margin (-t) (by simpa)
    constructor
    · simpa [slope,flipPoint] using v
    · simpa [slope,flipPoint] using u

end VertexDecision.Branches
