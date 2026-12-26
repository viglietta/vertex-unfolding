import VertexDecision.SheetRings

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open scoped Classical

variable {s : ℝ} {d : Descriptor} {a b : Flag} {p q : Pole}

def peg (p : Pole) : Option Bool → Flag
  | none => .face p
  | some false => .short p
  | some true => .long p

def coordinate (s : ℝ) : Option Bool → V2
  | none => 0
  | some false => short s
  | some true => long s

theorem peg_at (d : Descriptor) (s : ℝ) (p : Pole) (z : Option Bool) :
    d.atFlag s (peg p z) = quarter p (coordinate s z) := by
  rcases z with _|(_|_) <;> rfl

theorem peg_rear {l : Label} (s : ℝ) (z : Option Bool)
    (h : (if z = some true then l.owns else l.bond) = true) : coordinate s z ∈ rear s l := by
  cases l <;> rcases z with _|(_|_) <;>
    simp [Label.owns,Label.bond,coordinate,rear] at h ⊢

theorem peg_used (d : Descriptor) (p : Pole) (z : Option Bool) :
    d.required (peg p z) = if z = some true then (d.label p).owns else (d.label p).bond := by
  rcases z with _|(_|_) <;> rfl

theorem peg_mem (s : ℝ) (z : Option Bool) (h : d.required (peg p z) = true) :
    d.atFlag s (peg p z) ∈ d.cornerSet s := by
  rw [peg_at]
  rw [peg_used] at h
  have r := peg_rear s z h
  cases d with
  | tile l m n o =>
    have part (g j : Label) (e : coordinate s z ∈ rear s g) :
        coordinate s z ∈ piece s g j := by simp [piece,e]
    rw [Descriptor.cornerSet,Descriptor.outlineAt,ordinary]
    simp only [Lock.Plate.corners,Set.mem_ofPred_eq,List.mem_append]
    cases p with
    | bottom => exact .inl (.inl (.inl (part l m r)))
    | right => exact .inl (.inl (.inr (List.mem_map.mpr ⟨_,part m n r,rfl⟩)))
    | top => exact .inl (.inr (List.mem_map.mpr ⟨_,part n o r,rfl⟩))
    | left => exact .inr (List.mem_map.mpr ⟨_,part o l r,rfl⟩)
  | station own f =>
    cases p <;> simp [Descriptor.label,Label.bond,Label.owns] at h
    change coordinate s z ∈ rear s (attached own) at r
    change coordinate s z ∈ Lock.Plate.corners (station s own f)
    simp [Lock.Plate.corners,station,r]
  | _ => simp [Descriptor.label,Label.bond,Label.owns] at h

theorem flag_kind (a : Flag) : a = .tip ∨ a = .tail ∨ ∃ p z, a = peg p z := by
  cases a with
  | face w => exact .inr (.inr ⟨w,none,rfl⟩)
  | short w => exact .inr (.inr ⟨w,some false,rfl⟩)
  | long w => exact .inr (.inr ⟨w,some true,rfl⟩)
  | tip => exact .inl rfl
  | tail => exact .inr (.inl rfl)

theorem Descriptor.flag_mem (s : ℝ) (h : d.required a = true) : d.atFlag s a ∈ d.cornerSet s := by
  rcases flag_kind a with rfl|rfl|⟨p,z,rfl⟩
  · cases d with
    | station own f =>
      cases f with
      | test _ _ => contradiction
      | tether => simp [atFlag,apex,cornerSet,outlineAt,Lock.Plate.corners,Lock.Plate.station,front,Lock.Plate.tip]
      | jaw u v => cases u <;> cases v <;> first | contradiction |
          simp [atFlag,apex,cornerSet,outlineAt,Lock.Plate.corners,Lock.Plate.station,front,Lock.Plate.tip]
    | _ => first | contradiction | simp [atFlag,apex,cornerSet,outlineAt,Lock.Plate.corners]
  · cases d <;> first | contradiction |
      simp [atFlag,cornerSet,outlineAt,Lock.Plate.corners,Lock.Plate.link,bar]
  · exact peg_mem s z h

theorem peg_box (h : Tiny s) (z : Option Bool) :
    |(coordinate s z).1| ≤ 5/4 ∧ |(coordinate s z).2| ≤ 1/100 := by
  have r := grade_range h.1 h.sm
  rcases z with _|(_|_) <;>
    norm_num [coordinate,short,long,abs_le] <;>
    constructor <;> linarith [h.1,h.sm,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.1]

theorem quarter_unique {x y : V2} (a : |x.1| ≤ 5/4 ∧ |x.2| ≤ 1/100)
    (b : |y.1| ≤ 5/4 ∧ |y.2| ≤ 1/100) (e : quarter p x = quarter q y) : p = q ∧ x = y := by
  have k := congrArg Prod.fst e
  have l := congrArg Prod.snd e
  simp only [abs_le] at a b
  cases p <;> cases q <;> simp only [quarter,turn,Function.comp_apply,id_eq] at k l
  all_goals first | exact ⟨rfl,Prod.ext (by linarith) (by linarith)⟩ | exfalso; linarith

theorem peg_unique (h : Tiny s) {i j : Option Bool}
    (e : d.atFlag s (peg p i) = d.atFlag s (peg q j)) : peg p i = peg q j := by
  rw [peg_at,peg_at] at e
  obtain ⟨rfl,t⟩ := quarter_unique (peg_box h i) (peg_box h j) e
  have l := congrArg Prod.fst t
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;>
    norm_num [coordinate,short,long] at l <;> rfl

theorem peg_below (h : Tiny s) (z : Option Bool) : (quarter p (coordinate s z)).2 < 6 := by
  have b := peg_box h z
  simp only [abs_le] at b
  cases p <;> simp only [quarter,turn,Function.comp_apply,id_eq] <;> linarith

theorem Descriptor.flag_unique (h : Tiny s)
    (i : d.required a = true) (j : d.required b = true) (e : d.atFlag s a = d.atFlag s b) :
    a = b := by
  have pinned (o : Bool) (f : Front) (z : Flag) (active : (station o f).tip = true)
      (a : (station o f).required z = true) (b : (station o f).atFlag s z = (station o f).apex s) :
      z = .tip := by
    rcases flag_kind z with rfl|rfl|⟨p,k,rfl⟩
    · rfl
    · contradiction
    have t := peg_below (p := p) h k
    rw [← peg_at (station o f),b] at t
    cases f with
    | test _ _ => contradiction
    | tether => simp only [apex] at t; nlinarith [h.1,h.sm]
    | jaw _ _ => simp only [apex] at t; linarith
  have first (w : Descriptor) (x : Flag) (a : w.required .tip = true) (b : w.required x = true)
      (k : w.atFlag s x = w.atFlag s .tip) : x = .tip := by
    cases w with
    | tile _ _ _ _ => contradiction
    | station _ _ => exact pinned _ _ _ a b k
    | _ =>
      rcases flag_kind x with rfl|rfl|⟨u,y,rfl⟩
      · rfl
      · simp [atFlag,apex,E] at k
      · rw [peg_used] at b
        simp [label,Label.owns,Label.bond] at b
  have last (w : Descriptor) (u : Pole) (y : Option Bool) (a : w.required .tail = true)
      (b : w.required (peg u y) = true) : False := by
    rw [peg_used] at b
    cases w <;> first | contradiction | simp [label,Label.owns,Label.bond] at b
  rcases flag_kind a with rfl|rfl|⟨p,k,rfl⟩
  · exact (first d b i j e.symm).symm
  · rcases flag_kind b with rfl|rfl|⟨q,l,rfl⟩
    · exact first d _ j i e
    · rfl
    · exact (last _ _ _ i j).elim
  · rcases flag_kind b with rfl|rfl|⟨q,l,rfl⟩
    · exact first d _ j i e
    · exact (last _ _ _ j i).elim
    · exact peg_unique h e

end VertexDecision.Trace.Build
