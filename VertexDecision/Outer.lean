import VertexDecision.Attach

noncomputable section
namespace VertexDecision.Cap
open Flare Relation Patch

theorem mark_of_perimeter {m : Row} {k : Fin 3} {x : Socket}
    (h : (Sum.inr (m,k),x) ∈ perimeter ∨ (x,Sum.inr (m,k)) ∈ perimeter) :
    ∃ l, x = .inr (m,l) := by
  let id (p : Socket) := Sum.elim (fun _ => none) (fun k => some k.1) p
  have test : ∀ e ∈ perimeter, id e.1 = id e.2 := by decide
  have t : some m = id x := h.elim (fun e => test _ e) (fun e => (test _ e).symm)
  rcases x with a|⟨q,l⟩
  · cases t
  · exact ⟨l,congrArg Sum.inr (Prod.ext (Option.some.inj t).symm rfl)⟩

namespace Outline
open scoped Classical
variable {V T P : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)

abbrev UpperV (V P : Type) (sel : Nonroot r → Fin 3) := Glue.Vertex (Vertex V P sel) (UnitDisk P sel)
abbrev UpperF (P : Type) (sel : Nonroot r → Fin 3) := Glue.Piece (Piece P sel) (UnitDisk P sel)

def retain (x : Corner V T P) : UpperV V P sel := .inl (corner x)

theorem retain_inj : Function.Injective (retain (V := V) (P := P) sel) :=
  fun _ _ e => corner_injective (Sum.inl.inj e)

def foot (w : Option P) := L.low (L.wall w)

def ridge (w : Option P) := retain sel (L.foot w)

theorem ridge_inj : Function.Injective (L.ridge sel) := by
  intro w v h
  exact L.unique (Sum.inl.inj (retain_inj sel h))

def upperSlot (c : Bool) (p : P) (k : Fin 3) : UpperV V P sel := retain sel (S c p k)

theorem slot_inj {a b : Bool} {p q : P} {i j : Fin 3}
    (e : upperSlot (V := V) sel a p i = upperSlot sel b q j) :
    a = b ∧ p = q ∧ i = j := by
  have h := retain_inj sel e
  cases a <;> cases b <;> simp [S,slot,first,second] at h ⊢ <;> exact h.symm

theorem not_slot (w : Option P) (b : Bool) (p : P) (i : Fin 3) :
    L.ridge sel w ≠ upperSlot sel b p i := by
  intro eq
  cases retain_inj sel eq

def top (w : Option P) (x : UpperV V P sel) :=
  x = L.ridge sel w ∨ x = L.ridge sel (L.succ w) ∨
    ∃ b p k, host special b p = w ∧ k ≠ 1 ∧ x = upperSlot sel b p k

theorem top_ridge (w v : Option P) :
    L.top special sel w (L.ridge sel v) ↔ v = w ∨ v = L.succ w := by
  constructor
  · rintro (e|e|⟨b,p,k,_,_,e⟩)
    · exact .inl (L.ridge_inj sel e)
    · exact .inr (L.ridge_inj sel e)
    · exact (L.not_slot sel v b p k e).elim
  · rintro (rfl|rfl)
    · exact .inl rfl
    · exact .inr (.inl rfl)

theorem top_slot (w : Option P) (b : Bool) (p : P) (k : Fin 3) :
    L.top special sel w (upperSlot sel b p k) ↔ host special b p = w ∧ k ≠ 1 := by
  constructor
  · rintro (e|e|⟨c,q,i,u,v,j⟩)
    · exact (L.not_slot sel _ _ _ _ e.symm).elim
    · exact (L.not_slot sel _ _ _ _ e.symm).elim
    · obtain ⟨rfl,rfl,rfl⟩ := slot_inj sel j
      exact ⟨u,v⟩
  · rintro ⟨u,v⟩
    exact .inr (.inr ⟨b,p,k,u,v,rfl⟩)

def outer (x : Corner V T P) : Prop :=
  match kind x with
  | .inl _ => True
  | .inr (.inl _) => False
  | .inr (.inr (_,_,i)) => i ≠ 1

theorem top_outer {w : Option P} {x : UpperV V P sel} (h : L.top special sel w x) :
    ∃ y, outer y ∧ retain sel y = x := by
  rcases h with rfl|rfl|⟨b,p,k,_,v,rfl⟩
  · exact ⟨L.foot w,True.intro,rfl⟩
  · exact ⟨L.foot (L.succ w),True.intro,rfl⟩
  · exact ⟨S b p k,by simpa [outer] using v,rfl⟩

theorem ridge_end (w : Option P) :
    retain sel (L.low (turn (L.wall w))) = L.ridge sel (L.succ w) :=
  congrArg (retain sel) (congrArg Sum.inl (L.follow w))

theorem outer_pair {x y : Corner V T P} {i : Raw T P} (d : L.D special i x y)
    (a : outer x) (b : outer y) :
    L.Border special x y ∧ ∃ w, L.top special sel w (retain sel x) ∧
      L.top special sel w (retain sel y) := by
  have impossible (s : Side T) : ¬outer (H s : Corner V T P) := by simp [outer]
  rcases i with s|s|⟨k,c,p⟩
  · rw [Dsector] at d
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [outer] at a b
  · by_cases h : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed _).mp h
      rw [Dexit] at d
      rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (impossible _ a).elim
      · rw [L.ridge_end]
        exact ⟨.right w,w,.inr (.inr ⟨_,_,2,host_last special w,by decide,rfl⟩),.inr (.inl rfl)⟩
      · exact (impossible _ b).elim
    · rw [L.Dflip special h] at d
      rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [outer] at a b
  · rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) k with rfl|rfl|rfl
    · by_cases h : c = true ∧ p ≠ special
      · obtain ⟨rfl,h⟩ := h
        rw [L.Dbridge special h] at d
        rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨.bridge p h,some p,
            .inr (.inr ⟨false,p,2,by simp [host],by decide,rfl⟩),
            .inr (.inr ⟨true,p,0,by simp [host,h],by decide,rfl⟩)⟩
        · exact (impossible _ b).elim
        · exact (impossible _ a).elim
      · rw [L.Dentry special c p h] at d
        rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (impossible _ b).elim
        · exact (impossible _ a).elim
        · exact ⟨.left c p h,host special c p,.inl rfl,
            .inr (.inr ⟨c,p,0,rfl,by decide,rfl⟩)⟩
    · rw [Dfirst] at d
      rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [outer] at a b
    · rw [Dsecond] at d
      rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [outer] at a b

def common (x y : Vertex V P sel) :=
  ∃ d : UnitDisk P sel, ∃ a b : Fin 3, x = .inr (a,d) ∧ y = .inr (b,d)

theorem common_swap {x y : Vertex V P sel} (h : common sel x y) : common sel y x := by
  obtain ⟨d,a,b,p,q⟩ := h
  exact ⟨d,b,a,q,p⟩

theorem border_kind {x y : Corner V T P} (h : L.Border special x y) :
    common sel (corner x) (corner y) ∨
      ∃ w, L.top special sel w (retain sel x) ∧ L.top special sel w (retain sel y) := by
  cases h with
  | opening s => exact .inl ⟨along (interior s.2),_,_,rfl,rfl⟩
  | first b p => exact .inl ⟨along (if b then second p else first p),_,_,rfl,rfl⟩
  | second b p => exact .inl ⟨along (if b then second p else first p),_,_,rfl,rfl⟩
  | left b p h =>
    exact .inr ⟨_,.inl rfl,.inr (.inr ⟨b,p,0,rfl,by decide,rfl⟩)⟩
  | right w =>
    rw [L.ridge_end]
    exact .inr ⟨w,.inr (.inr ⟨_,_,2,host_last special w,by decide,rfl⟩),.inr (.inl rfl)⟩
  | bridge p h =>
    exact .inr ⟨some p,.inr (.inr ⟨false,p,2,by simp [host],by decide,rfl⟩),
      .inr (.inr ⟨true,p,0,by simp [host,h],by decide,rfl⟩)⟩

def atTop (x y : UpperV V P sel) :=
  ∃ w, L.top special sel w x ∧ L.top special sel w y

theorem atTop_swap {x y : UpperV V P sel} (h : L.atTop special sel x y) :
    L.atTop special sel y x := by
  obtain ⟨w,u,v⟩ := h
  exact ⟨w,v,u⟩

theorem not_unique {A : Type} {q : A → Prop}
    (two : ExactlyTwo q) (one : ∃! a, q a) : False := by
  obtain ⟨a,b,n,t⟩ := two
  obtain ⟨w,_,u⟩ := one
  exact n ((u _ ((t a).mpr (.inl rfl))).trans (u _ ((t b).mpr (.inr rfl))).symm)

theorem old_kind {x y : Corner V T P} (ne : x ≠ y)
    (h : ∃! f, L.Touch special sel order (corner x) (corner y) f) :
    common sel (corner x) (corner y) ∨ L.atTop special sel (retain sel x) (retain sel y) := by
  obtain ⟨f,u,v⟩ := h.exists
  rcases (L.face_edges special (source sel f) x y).mpr
     ⟨ne,L.project special sel order u,L.project special sel order v⟩ with a|a
  · by_cases b : L.Border special x y
    · exact L.border_kind special sel b
    · exact (not_unique (L.old_internal special sel order a b) h).elim
  · by_cases b : L.Border special y x
    · exact (L.border_kind special sel b).imp (common_swap sel) (L.atTop_swap special sel)
    · have rev {x' y'} : L.Touch special sel order y' x' = L.Touch special sel order x' y' :=
        funext fun _ => propext and_comm
      have ctr := L.old_internal special sel order a b
      rw [rev] at ctr
      exact (not_unique ctr h).elim

theorem mesh_kind {x y : Vertex V P sel} (e : L.edge special sel order x y)
    (single : ∃! f, L.Touch special sel order x y f) :
    common sel x y ∨ L.atTop special sel (.inl x) (.inl y) := by
  rcases e with ⟨a,b,⟨i,h⟩,rfl,rfl⟩|⟨k,c,a,b,h,rfl,rfl⟩
  · exact L.old_kind special sel order ((L.face_edges special i a b).mp h).1 single
  by_cases new : (∃ z, a = .inr z) ∨ (∃ z, b = .inr z)
  · rcases L.counts_in_cell special sel order c h new with ⟨p,_⟩|⟨_,two⟩
    · rcases new with ⟨⟨m,j⟩,rfl⟩|⟨⟨m,j⟩,rfl⟩
      · obtain ⟨l,rfl⟩ := mark_of_perimeter p
        exact .inl ⟨Patch.tag m c,j,l,rfl,rfl⟩
      · obtain ⟨l,rfl⟩ := mark_of_perimeter p.symm
        exact .inl ⟨Patch.tag m c,l,j,rfl,rfl⟩
    · exact (not_unique two single).elim
  rcases a with i|p
  · rcases b with j|q
    · let τ := L.arranged special sel order c
      have distinct : orig τ i ≠ orig τ j :=
        (orig_injective ((L.roof_proper special c.val).order (order c))).ne
          (fun q => (local_counts h).1 (congrArg Sum.inl q))
      exact L.old_kind special sel order distinct single
    · exact (new (.inr ⟨q,rfl⟩)).elim
  · exact (new (.inl ⟨p,rfl⟩)).elim

theorem gap_top {d : UnitDisk P sel} {i j : Fin 3} (h : gap sel d i j) :
    L.atTop special sel (.inl (.inr (i,d))) (.inl (.inr (j,d))) := by
  have each (b : Bool) (p : P) (k : Fin 3) (ne : k ≠ 1) :
      L.top special sel (host special b p) (upperSlot sel b p k) :=
    .inr (.inr ⟨b,p,k,rfl,ne,rfl⟩)
  rcases h with ⟨⟨p,rfl|rfl⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨_,each false p 0 (by decide),each false p 2 (by decide)⟩
  · exact ⟨_,each false p 2 (by decide),each false p 0 (by decide)⟩
  · exact ⟨_,each true p 0 (by decide),each true p 2 (by decide)⟩
  · exact ⟨_,each true p 2 (by decide),each true p 0 (by decide)⟩

theorem boundary_of_disk (d : UnitDisk P sel) {a b : DiskMap.Pt} (e : DiskMap.Arc a b)
    (h : ∃! f, Glue.onBoth (L.allUses special sel order chart)
      (Glue.place (mount sel chart) d a) (Glue.place (mount sel chart) d b) f) :
    L.atTop special sel (Glue.place (mount sel chart) d a) (Glue.place (mount sel chart) d b) := by
  cases e with
  | boundary i j ne =>
    rcases L.all_rims special sel order chart d i j ne with ⟨p,_⟩|⟨_,q⟩
    · exact L.gap_top special sel p
    · exact (not_unique q h).elim
  | spoke i => exact (not_unique (Glue.disk_internal _ _ (mount_disjoint sel chart) d
      (DiskMap.spoke_count i) (.inr ⟨_,rfl⟩)) h).elim
  | ledge i => exact (not_unique (Glue.disk_internal _ _ (mount_disjoint sel chart) d
      (DiskMap.ledge_count i) (.inl ⟨_,rfl⟩)) h).elim
  | peak i => exact (not_unique (Glue.disk_internal _ _ (mount_disjoint sel chart) d
      (DiskMap.peak_count i) (.inl ⟨_,rfl⟩)) h).elim

theorem exposed {x y : UpperV V P sel} (e : L.allEdges special sel order chart x y)
    (h : ∃! f, Glue.onBoth (L.allUses special sel order chart) x y f) :
    L.atTop special sel x y := by
  rcases e with ⟨a,b,old,rfl,rfl⟩|⟨d,u,v,p,rfl,rfl⟩
  · have one : ∃! f, L.Touch special sel order a b f := by
      rcases L.mesh_counts special sel order old with single|⟨f,g,n,t⟩
      · exact single
      · obtain ⟨k,_,uni⟩ := h
        exact (n (Sum.inl.inj ((uni (.inl f) ((t f).mpr (.inl rfl))).trans
          (uni (.inl g) ((t g).mpr (.inr rfl))).symm))).elim
    rcases L.mesh_kind special sel order old one with ⟨d,i,j,rfl,rfl⟩|done
    · have ne : i ≠ j := fun eq => L.edge_simple special sel order _ (eq ▸ old)
      let a := (chart d).symm i
      let b := (chart d).symm j
      have pair := L.all_rims special sel order chart d a b ((chart d).symm.injective.ne ne)
      simp only [mount,a,b,Equiv.apply_symm_apply] at pair
      rcases pair with ⟨gap,_⟩|⟨_,ctr⟩
      · exact L.gap_top special sel gap
      · exact (not_unique ctr h).elim
    · exact done
  · rcases p with p|p
    · exact L.boundary_of_disk special sel order chart d p h
    · have rev {z w} : Glue.onBoth (L.allUses special sel order chart) z w =
          Glue.onBoth (L.allUses special sel order chart) w z :=
        funext fun _ => propext and_comm
      rw [rev] at h
      exact L.atTop_swap special sel (L.boundary_of_disk special sel order chart d p h)

theorem is_slot {d : UnitDisk P sel} {i : Fin 3} {x : Corner V T P}
    (h : outer x) (e : corner x = (Sum.inr (i,d) : Vertex V P sel)) :
    (∃ p, d = along (first p) ∨ d = along (second p)) ∧ i ≠ 1 := by
  rcases x with v | ⟨l,((t|p)|p)⟩
  · cases e
  · exact False.elim h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
    exact ⟨⟨p,.inl rfl⟩,h⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
    exact ⟨⟨p,.inr rfl⟩,h⟩

theorem shared_disk_gap {x y : Corner V T P} {d : UnitDisk P sel} {f : DiskMap.Panel}
    (u : outer x) (v : outer y) (ne : x ≠ y)
    (a : L.allUses special sel order chart (.inr (d,f)) (retain sel x))
    (b : L.allUses special sel order chart (.inr (d,f)) (retain sel y)) :
    ∃ i j, corner x = mount sel chart d i ∧ corner y = mount sel chart d j ∧
      i ≠ j ∧ gap sel d (chart d i) (chart d j) := by
  obtain ⟨i|q,_,p⟩ := a
  · obtain ⟨j|s,_,r⟩ := b
    · have a1 : corner x = mount sel chart d i := (Sum.inl.inj p).symm
      have b1 : corner y = mount sel chart d j := (Sum.inl.inj r).symm
      obtain ⟨w,t⟩ := is_slot sel (d := d) (i := chart d i) u a1
      have z := (is_slot sel (d := d) (i := chart d j) v b1).2
      have ij : i ≠ j := by
        intro eq
        subst j
        exact ne (corner_injective (a1.trans b1.symm))
      have lim : ∀ a b : Fin 3, a ≠ b → a ≠ 1 → b ≠ 1 →
          (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) := by decide
      exact ⟨i,j,a1,b1,ij,w,lim _ _ ((chart d).injective.ne ij) t z⟩
    · cases r
  · cases p

theorem upper_contact {x y : UpperV V P sel} {u v : Option P} (ne : x ≠ y)
    (a : L.top special sel u x) (b : L.top special sel v y)
    (both : ∃ f, Glue.onBoth (L.allUses special sel order chart) x y f) :
    L.allEdges special sel order chart x y ∧
      ∃! f, Glue.onBoth (L.allUses special sel order chart) x y f := by
  obtain ⟨x,hx,rfl⟩ := L.top_outer special sel a
  obtain ⟨y,hy,rfl⟩ := L.top_outer special sel b
  have distinct : x ≠ y := fun h => ne (congrArg (retain sel) h)
  obtain ⟨f|⟨d,f⟩,m,n⟩ := both
  · have old := (L.face_edges special (source sel f) x y).mpr
      ⟨distinct,L.project special sel order m,L.project special sel order n⟩
    have r : L.ready special sel order (corner x) (corner y) := by
      rcases old with e|e
      · exact L.ready_border special sel order (L.outer_pair special sel e hx hy).1
      · exact L.ready_back special sel order
          (L.ready_border special sel order (L.outer_pair special sel e hy hx).1)
    refine ⟨.inl ⟨_,_,r.1,rfl,rfl⟩,.inl f,⟨m,n⟩,?_⟩
    rintro (g|⟨d,g⟩) ⟨i,j⟩
    · exact congrArg Sum.inl (r.2.unique ⟨i,j⟩ ⟨m,n⟩)
    · obtain ⟨l,k,p,q,_,bad⟩ := L.shared_disk_gap special sel order chart hx hy distinct i j
      have t : L.Touch special sel order (corner x) (corner y) f := ⟨m,n⟩
      rw [p,q] at t
      exact (L.gap_empty special sel order bad ⟨f,t⟩).elim
  · obtain ⟨i,j,e,g,ij,h⟩ := L.shared_disk_gap special sel order chart hx hy distinct m n
    unfold retain
    rw [e,g]
    rcases L.all_rims special sel order chart d i j ij with ⟨_,only⟩|⟨no,_⟩
    · exact ⟨.inr ⟨d,_,_,.inl (.boundary i j ij),rfl,rfl⟩,only⟩
    · exact (no h).elim

theorem no_low_pair {u v : Option P} (ne : u ≠ v) :
    ¬∃ f, Glue.onBoth (L.allUses special sel order chart) (L.ridge sel u) (L.ridge sel v) f := by
  rintro ⟨f|⟨d,g⟩,m,n⟩
  · have coord : L.foot u ≠ L.foot v := fun eq => ne (L.ridge_inj sel (congrArg (retain sel) eq))
    have q := L.project special sel order (x := L.foot u) (f := f) m
    have r := L.project special sel order (x := L.foot v) (f := f) n
    rcases (L.face_edges special _ _ _).mpr ⟨coord,q,r⟩ with e|e <;>
      have h := (L.darts special e).1 <;> simp [foot,lookup] at h
  · obtain ⟨p|p,_,e⟩ := m <;> cases e

theorem upper_reverse {x y : UpperV V P sel} (h : L.allEdges special sel order chart x y) :
    L.allEdges special sel order chart y x := by
  rcases h with ⟨a,b,e,rfl,rfl⟩|⟨d,a,b,e,rfl,rfl⟩
  · exact .inl ⟨b,a,L.edge_symm special sel order e,rfl,rfl⟩
  · exact .inr ⟨d,b,a,e.symm,rfl,rfl⟩

theorem upper_simple (x : UpperV V P sel) : ¬ L.allEdges special sel order chart x x := by
  rintro (⟨a,b,e,p,q⟩|⟨d,a,b,e,p,q⟩)
  · obtain rfl := Sum.inl.inj (p.trans q.symm)
    exact L.edge_simple special sel order _ e
  · obtain rfl := (Glue.disjoint_places _ (mount_disjoint sel chart) (p.trans q.symm)).2
    have imp {v w : DiskMap.Pt} (a : DiskMap.Arc v w) : v ≠ w := by
      cases a with
      | boundary _ _ ne => exact Sum.inl_injective.ne ne
      | spoke i => simp [DiskMap.base,DiskMap.band]
      | peak i => simp [DiskMap.tip,DiskMap.band]
      | ledge i => exact fun eq => DiskMap.next_ne i (Option.some.inj (Sum.inr.inj eq.symm))
    exact e.elim (fun h => imp h rfl) (fun h => imp h rfl)

theorem top_support {w : Option P} {x : UpperV V P sel}
    (h : L.top special sel w x) :
    ∃ y, L.top special sel w y ∧ L.allEdges special sel order chart x y := by
  rcases h with rfl|rfl|⟨b,p,k,rfl,hk,rfl⟩
  · have start (b : Bool) (p : P) (hw : host special b p = w)
        (hp : ¬(b = true ∧ p ≠ special)) :
        ∃ y, L.top special sel w y ∧ L.allEdges special sel order chart (L.ridge sel w) y := by
      subst w
      exact ⟨upperSlot sel b p 0,.inr (.inr ⟨_,_,_,rfl,by decide,rfl⟩),
        .inl ⟨_,_,(L.ready_border special sel order (.left b p hp)).1,rfl,rfl⟩⟩
    cases w with
    | none => exact start true special (by simp [host]) (by simp)
    | some p => exact start false p (by simp [host]) (by simp)
  · let b := (last special w).1
    let p := (last special w).2
    rw [← L.ridge_end]
    refine ⟨upperSlot sel b p 2,.inr (.inr ⟨b,p,2,host_last special w,by decide,rfl⟩),?_⟩
    exact L.upper_reverse special sel order chart
      (.inl ⟨_,_,(L.ready_border special sel order (.right w)).1,rfl,rfl⟩)
  · obtain ⟨j,hj,ne⟩ : ∃ j : Fin 3, j ≠ 1 ∧ k ≠ j :=
      (by decide : ∀ k : Fin 3, ∃ j : Fin 3, j ≠ 1 ∧ k ≠ j) k
    let d : UnitDisk P sel := along (if b then second p else first p)
    refine ⟨upperSlot sel b p j,.inr (.inr ⟨b,p,j,rfl,hj,rfl⟩),?_⟩
    refine .inr ⟨d,_,_,.inl (.boundary _ _ ((chart d).symm.injective.ne ne)),?_,?_⟩ <;>
      simp only [DiskMap.base,Glue.place,mount,Equiv.apply_symm_apply] <;> rfl

end Outline
end VertexDecision.Cap
