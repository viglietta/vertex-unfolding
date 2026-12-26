import SingleCut.Projection
import SingleCut.Inventory
import SingleCut.Compiler
import SingleCut.Spokes
import SingleCut.Decision

namespace SingleCut
open Marked Masks

structure Body {ι : Type} (d : Problem ι) (V : Type) (m : Nat) where
  valid : Mask m → Bool
  layout : Spokes.Layout ι (Slots.Item d.cnf) m
  u : Fin m → V
  v : Fin m → V
  inside : Fin m → Prop
  left : V
  right : V
  P : Lit ι → V
  Q : Lit ι → V
  Y : Lit ι → V
  ordinary : Slots.Item d.cnf → V
  fixed : List V
  w : V → Nat
  offset : Nat
  scale : Nat

namespace Body
variable {ι V : Type} {d : Problem ι} {m : Nat} (b : Body d V m)

abbrev Valid := {s : Mask m // b.valid s = true}

def move (a c : b.Valid) := Masks.Step b.valid a.val c.val
def edges (s : Mask m) := Forest.cutAdj b.u b.v b.inside (fun k => s k = true)
def side (s : Mask m) (a : V) := Reach (b.edges s) a b.left
noncomputable def items := Inventory.items d.hardware b.P b.Q b.ordinary
def lights := d.labels.map b.Y
noncomputable def all := b.fixed ++ b.items ++ b.lights
noncomputable def cap := b.offset + b.scale * d.U
noncomputable def span := b.scale * d.B
noncomputable def endpoint (x : ι → Bool) := Spokes.place b.layout (Column.choose x) (d.switches x)

noncomputable def patch : Patch b.Valid V ι where
  cut s := b.edges s.val
  left := b.left
  right := b.right
  vertices := b.all
  weight := b.w
  cap := b.cap
  width := b.span
  marker := b.P

structure Design : Prop where
  distinct : ∀ {l k}, b.P l = b.P k → l = k
  large : b.lights.length < b.scale
  wp : ∀ l, b.w (b.P l) = b.scale * d.B
  wq : ∀ l, b.w (b.Q l) = b.scale * (d.B - d.weight l)
  wo : ∀ j, b.w (b.ordinary j) = b.scale * Slots.weight j
  wy : ∀ l, b.w (b.Y l) = 1
  pinned : ∀ v ∈ b.fixed, b.span < b.w v
  extra : ∀ l, b.Y l ≠ b.right
  neighbors : ∀ s l a, b.edges s (b.Y l) a → a = b.left ∨ a = b.P l ∨ a = b.Q l
  spoke : ∀ s l bit, s (b.layout.edge (.pair l .P) bit) = true →
    b.edges s (b.P l) (if bit then b.left else b.right)
  baseline : ∀ x, models d.cnf x → mass b.fixed b.w (b.side (b.endpoint x)) = b.offset

structure G1 : Prop where
  sep : ∀ s : b.Valid, ¬ Reach (b.edges s.val) b.left b.right
  roots : ∀ (s : b.Valid) v, b.side s.val v ∨ Reach (b.edges s.val) v b.right
  upper : ∀ s : b.Valid, mass b.all b.w (b.side s.val) ≤ b.cap
  lower : ∀ s : b.Valid, b.cap ≤ mass b.all b.w (b.side s.val) + b.span

def G2 : Prop := ∀ a j, Column.Fits d.hardware a j →
    b.valid (Spokes.place b.layout a j) = true

variable {b}

theorem window (h : b.Design) (g : b.G1) : b.patch.Window b.move where
  undirected := fun _ => Forest.cutAdj_symm
  separated := g.sep
  attached := g.roots
  deletion := fun e => Masks.Step.deletion e
  upper := g.upper
  lower := g.lower
  positive := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h.large) (by unfold Problem.B; omega)
  distinct := h.distinct
  listed := by
    intro l
    have listed : b.P l ∈ b.items := by
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨l, d.label_mem _, rfl⟩))
    exact List.mem_append_left _ (List.mem_append_right _ listed)
  heavy := h.wp

theorem G2.endpoint_valid (f : b.G2) {x : ι → Bool} (hx : models d.cnf x) :
    b.valid (b.endpoint x) = true := f _ _ (d.fits hx)

theorem code (h : b.Design) (g : b.G1) (x : ι → Bool) (hv : b.valid (b.endpoint x) = true) :
    b.patch.Code ⟨b.endpoint x,hv⟩ x := by
  intro i a
  have use : ∀ bit, Spokes.setting (Column.choose x (i,a)) .P = bit →
      b.edges (b.endpoint x) (b.P (i,a)) (if bit then b.left else b.right) := by
    intro bit hb
    apply h.spoke
    simp [endpoint,Spokes.bit,hb]
  change b.side (b.endpoint x) (b.P (i,a)) ↔ x i = a
  by_cases eq : x i = a
  · exact ⟨fun _ => eq, fun _ => Reach.single
      (use true (by simp [Column.choose,eq,Spokes.setting]))⟩
  · refine ⟨fun left => ?_, fun t => (eq t).elim⟩
    have right : b.edges (b.endpoint x) (b.P (i,a)) b.right :=
      use false (by simp [Column.choose,eq,Spokes.setting])
    exact (g.sep ⟨_,hv⟩ ((Reach.reverse Forest.cutAdj_symm left).trans (.single right))).elim

theorem fixed_mass (h : b.Design) (g : b.G1) {s t : b.Valid} (p : Reach b.move s t) :
    mass b.fixed b.w (b.side s.val) = mass b.fixed b.w (b.side t.val) := by
  unfold mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  have listed : v ∈ b.all := List.mem_append_left _ (List.mem_append_left _ hv)
  have same : b.side s.val v ↔ b.side t.val v := (window h g).freeze listed (h.pinned v hv) p
  by_cases p : b.side s.val v
  · simp [p,same.mp p]
  · have q := mt same.mpr p
    simp [p,q]

theorem decoder (h : b.Design) (g : b.G1) {s : b.Valid}
    (offset : mass b.fixed b.w (b.side s.val) = b.offset) :
    b.patch.Decodes b.move s (models d.cnf) := by
  intro t route top
  let owns := b.side t.val
  have atCap : mass b.items b.w owns + mass b.lights b.w owns = b.scale * d.U := by
    change mass (b.fixed ++ b.items ++ b.lights) b.w (b.side t.val) =
      b.offset + b.scale * d.U at top
    rw [Inventory.append, Inventory.append, ← fixed_mass h g route, offset, Nat.add_assoc] at top
    exact Nat.add_left_cancel top
  have scaled : ∀ a ∈ b.items, b.scale ∣ b.w a :=
    Inventory.scaled d.hardware b.P b.Q b.ordinary b.w b.scale h.wp h.wq h.wo
  have unit : ∀ v ∈ b.lights, b.w v = 1 := by
    intro v mem
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
    exact h.wy l
  have excluded : ∀ l, ¬(owns (b.P l) ∧ owns (b.Q l)) := by
    intro l
    have mem : b.Y l ∈ b.lights := List.mem_map.mpr ⟨l,d.label_mem _,rfl⟩
    exact Extras.pairExcluded scaled unit h.large atCap mem (g.roots t _) (h.extra l)
      (h.neighbors t.val l)
  have lightZero : mass b.lights b.w owns = 0 := by
    have div : b.scale ∣ mass b.lights b.w owns :=
      (Nat.dvd_add_right (Extras.divisible scaled)).mp (atCap ▸ Nat.dvd_mul_right _ _)
    exact Nat.eq_zero_of_dvd_of_lt div (Nat.lt_of_le_of_lt (Extras.unitBound unit) h.large)
  obtain ⟨j,eq⟩ := Inventory.split d.hardware b.P b.Q b.ordinary b.w b.scale h.wp h.wq h.wo owns
  rw [lightZero,Nat.add_zero] at atCap
  have pos : 0 < b.scale := Nat.lt_of_le_of_lt (Nat.zero_le _) h.large
  exact d.read (j := j) (P := fun l => owns (b.P l)) (Q := fun l => owns (b.Q l)) excluded
    (Nat.eq_of_mul_eq_mul_left pos (eq.symm.trans atCap))

private theorem valid_walk {a c : Mask m} (ha : b.valid a = true) (hc : b.valid c = true)
    (r : Reach (Masks.Step b.valid) a c) : Reach b.move ⟨a,ha⟩ ⟨c,hc⟩ := by
  induction r with
  | refl => exact .refl _
  | @step i j k e _ ih =>
    have edge : b.move ⟨i,ha⟩ ⟨j,e.2.1⟩ := e
    exact .step edge (ih e.2.1 hc)

theorem iff_flips (h : b.Design) (g : b.G1) (f : b.G2) {x y : ι → Bool}
    (hx : models d.cnf x) (hy : models d.cnf y) :
    Reach (Masks.Step b.valid) (b.endpoint x) (b.endpoint y) ↔
      Reach (Flip (models d.cnf)) x y := by
  constructor
  · intro path
    have start := f.endpoint_valid hx
    have finish := f.endpoint_valid hy
    have walk := valid_walk start finish path
    exact Patch.project (window h g) (decoder h g (s := ⟨_,start⟩) (h.baseline x hx))
      (.refl _) hx hy (code h g x start) (code h g y finish) walk
  · exact d.lift (Spokes.realizes _ _ _ f) (fun e => e.symmetric)

end Body
end SingleCut
