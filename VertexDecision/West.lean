import VertexDecision.Peg
import VertexDecision.Install

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


variable {u v p q : Main Q} {w r f g : Pole} {c d : Bool}

variable {L : ℕ} {a' : Pt} {o : Node}

theorem bay_west (z : Slot) (v : Node) (e : v = z.left ∨ v = z.right) :
    20480*(v.col:ℤ) - 10240 ≤ 4*z.origin.1 := by
  rcases e with rfl|rfl <;> cases z with
  | rise i j => cases i <;> simp [Slot.origin,Slot.left,Slot.right,Slot.bay,Bay.center,Bay.addr,Node.col] <;> omega
  | _ => simp [Slot.origin,Slot.left,Slot.right,Slot.bay,Bay.center,Bay.addr,Node.col]; omega

theorem bay_limit (z : Slot) : 0 ≤ z.origin.1 := by
  cases z <;> simp [Slot.origin,Slot.bay,Bay.center,Bay.addr] <;> omega

theorem carrier_west (h : a' ∈ carrier L designs o) :
    -7682 ≤ a'.1 ∧ 20480*(o.col:ℤ)-12802 ≤ a'.1 ∧
    (a'.1 = -7682 → o.col=0) := by
  obtain ⟨p,f,h⟩ := h
  have w := (bound_stamp h).1
  simp only [abs_le] at w
  rcases f with f|⟨z,_,f⟩
  · have i := (o.box f).1
    simp only [Node.origin] at i
    omega
  · have i := (Slot.collar f).1.1
    rw [abs_lt] at i
    have j := bay_west z o (f.imp And.left And.left)
    have k := bay_limit z
    omega

theorem base_west (t : Port) :
    -1400 ≤ t.base.1 ∧ 20480*(t.owns.col:ℤ)-11640 ≤ t.base.1 := by
  have i := bay_limit t.slot
  have j := bay_west t.slot t.owns (by unfold Port.owns; split <;> simp)
  have k := Rail.span t.num
  cases e : t.slot.swap <;> simp [Port.base,anchor,Slot.bring,e,Rail.a] <;> omega

theorem twig_west (t : Twigs Q) :
    -1445 ≤ (pointOf Q (.inr t)).1 ∧
    20480*((home Q (.inr t)).col:ℤ)-11685 ≤ (pointOf Q (.inr t)).1 := by
  have i := base_west t.1.port
  have j := abs_lt.mp (twig_zone t.1 t.2).1
  change -1445 ≤ (setting t.1 t.2).pt.1 ∧ 20480*(t.1.port.owns.col:ℤ)-11685 ≤ (setting t.1 t.2).pt.1
  omega

theorem leftmost (u : Main Q) :
    -7682 ≤ (pointOf Q u).1 ∧
    20480*((home Q u).col:ℤ)-12802 ≤ (pointOf Q u).1 ∧
    ((pointOf Q u).1 = -7682 → (home Q u).col=0) := by
  rcases u with a|t
  · exact carrier_west a.2.property
  · have i := twig_west t
    omega

theorem west_only (g : GridPieces (n+3*m)) (h : (padAt g).1 = -7682) (w : Pole)
    (bond : (latticeDesc Q g).bonded w = true) : w = .right := by
  have a : mask (padAt g).1 (padAt g).2 := carrier_mask g.2.property
  have e := (bond_grid g w).mp bond
  have b := patch.mask e
  cases w with
  | left =>
    rcases e with t|⟨p,_,_,_,k,_⟩
    · have s := (carrier_west (((tilesOf _ _ _).at_site _ _ t).2.1)).1
      simp only [advance] at s
      omega
    · rw [k] at h
      have y := (base_west p).1
      have r := abs_lt.mp (p.short (by decide : |(46:ℤ)| < 47)).1
      omega
  | _ => simp only [advance,mask] at a b; first | rfl | omega

theorem west_kind (Q : Fin m → Equation (Fin n)) (g : GridPieces (n+3*m)) (h : (padAt g).1 = -7682) :
    ∃ b, latticeDesc Q g = .tile .plain b .plain .plain := by
  have label (w : Pole) (nw : w ≠ .right) :
      adapt (n+3*m) (active Q) (node g.1) (padAt g) (advance (padAt g) w) = .plain := by
    have ne : ¬patch (n+3*m) (active Q) (node g.1) (padAt g) (advance (padAt g) w) :=
      fun t => nw (west_only g h w ((bond_grid g w).mpr t))
    simp [adapt,Trace.marking,ne]
  unfold latticeDesc
  simp only [label .bottom (by decide),label .left (by decide),label .top (by decide)]
  exact ⟨_,rfl⟩

def westTile (L : ℕ) : GridPieces L :=
  ⟨.inl (0,0),⟨(-7682,0),(-1920,0),.inl (by
    simp [node,Node.foot,regular,Node.col,Node.Y]),by norm_num [stamp,offset]⟩⟩

def westPoint (s : ℝ) := quarter .left (short s)

theorem west_mem (Q : Fin m → Equation (Fin n)) (s : ℝ) :
    westPoint s ∈ (latticeDesc Q (westTile _)).cornerSet s := by
  obtain ⟨b,e⟩ := west_kind Q (westTile _) rfl
  rw [e]
  simp [Descriptor.cornerSet,Descriptor.outlineAt,Lock.Plate.corners,ordinary,westPoint,
    quarter,piece,rear]

theorem west_free (Q : Fin m → Equation (Fin n)) (tiny : Tiny s) (f : Flag)
    (a : (latticeDesc Q (westTile _)).required f = true) :
    (latticeDesc Q (westTile _)).atFlag s f ≠ westPoint s := by
  obtain ⟨b,e⟩ := west_kind Q (westTile _) rfl
  rw [e] at a ⊢
  rcases flag_kind f with rfl|rfl|⟨w,g,rfl⟩
  · contradiction
  · contradiction
  rw [peg_used] at a
  rw [peg_at]
  have i := abs_le.mp (peg_box tiny g).2
  cases w <;> try (split at a <;> contradiction)
  intro h
  have q := congrArg Prod.fst h
  simp [westPoint,quarter,turn,short] at q
  linarith [tiny.sm]

end VertexDecision.Trace.Build
