import VertexDecision.Stations

namespace VertexDecision.Trace

def Pole.ray : Pole → ℤ → Pt
  | .top,k => (0,k)
  | .bottom,k => (0,-k)
  | .left,k => (-k,0)
  | .right,k => (k,0)

def Pole.swap : Pole → Pole
  | .top => .right
  | .bottom => .left
  | .left => .bottom
  | .right => .top

def choice (z : Slot) (i : Fin 8) : Pole := (designs z i).getD .top

theorem chosen (z : Slot) (i : Fin 8) : designs z i = some (choice z i) := by
  unfold choice designs
  split_ifs <;> rfl

structure Port where
  slot : Slot
  num : Fin 8
  left : Bool
  deriving DecidableEq

namespace Port

def owns (p : Port) := if p.left then p.slot.left else p.slot.right
def base (p : Port) := anchor (p.slot.bring (Rail.a p.num))
def direction (p : Port) :=
  if p.slot.swap then (choice p.slot p.num).swap else choice p.slot p.num
def point (p : Port) (k : ℤ) :=
  p.base + p.direction.ray (if p.left then k else -k)
def Used (L : ℕ) (p : Port) := p.slot.used L

variable {L : ℕ} {p q : Port} {x : Pt} {v : Node} {k l : ℤ}

theorem site (p : Port) : center p.base = focus p.slot p.num := rfl

theorem support (h : p.Used L) : p.owns.used L := by
  unfold Used at h
  unfold owns
  split
  · exact (endpoints h).1
  · exact (endpoints h).2

theorem distance (p : Port) (k l : ℤ) :
    (|(p.point k).1-(p.point l).1| = |k-l| ∧ (p.point k).2=(p.point l).2) ∨
    (|(p.point k).2-(p.point l).2| = |k-l| ∧ (p.point k).1=(p.point l).1) := by
  unfold point
  cases p.direction <;> cases p.left <;> simp [Pole.ray,abs_eq_max_neg] <;> omega

theorem next (p : Port) (k : ℤ) : step (p.point k) (p.point (k+1)) := by
  have := p.distance k (k+1)
  simp only [step,abs_eq_max_neg] at this ⊢
  omega

@[simp] theorem zero (p : Port) : p.point 0 = p.base := by
  unfold point
  cases p.direction <;> simp [Pole.ray]

theorem short (p : Port) {k l : ℤ} (h : |k| < l) : near l (p.point k) p.base := by
  have a := p.distance k 0
  rw [zero] at a
  simp only [near,abs_eq_max_neg] at h a ⊢
  omega

theorem at_center (p : Port) :
    p.point 48 = anchor (p.slot.bring (if p.left then
      (choice p.slot p.num).endPt + Rail.a p.num
      else Rail.a p.num - (choice p.slot p.num).endPt)) := by
  unfold point base direction Slot.bring
  cases p.slot.swap <;> cases choice p.slot p.num <;> cases p.left <;>
    ext <;> simp [Pole.endPt,Pole.swap,Pole.ray,anchor] <;> ring

theorem end_mem (h : p.Used L) : p.point 46 ∈ carrier L designs p.owns := by
  let a := Rail.a p.num
  let d := (choice p.slot p.num).endPt
  let w := p.slot.bring (if p.left then d+a else a-d)
  have f : w ∈ paths L designs p.owns := by
    obtain ⟨x,y⟩ := access (A := designs) h (chosen p.slot p.num)
    unfold w owns
    split
    · exact x
    · exact y
  have e : anchor w = p.point 48 := p.at_center.symm
  refine ⟨w,f,?_⟩
  change offset ((p.point 46).1-(anchor w).1) ((p.point 46).2-(anchor w).2)
  rw [e]
  rcases p.distance 46 48 with ⟨a,b⟩|⟨a,b⟩
  · exact .inr (.inl ⟨a,sub_eq_zero.mpr b⟩)
  · exact .inr (.inr ⟨sub_eq_zero.mpr b,a⟩)

theorem unused (p : Port) (h : |k| < 46) : p.point k ∉ carrier L designs v :=
  fun e => free e p.slot p.num (p.short h)

theorem exclusive (h : p.Used L) (a : x ∈ carrier L designs v) (n : near 44 x (p.point 46)) :
    v = p.owns := by
  by_contra ne
  exact carrier_apart ne a (end_mem h) n

theorem bands (h : near 400 p.base q.base) : p.slot=q.slot ∧ p.num=q.num := by
  let a (p : Port) := p.slot.bring (Rail.a p.num)
  have e : near 100 (a p) (a q) := by
    simp only [near,base,anchor,abs_lt] at h
    simp only [near,a,abs_lt]
    omega
  have g (p : Port) : near 351 (a p) p.slot.origin := by
    unfold a
    rw [← p.slot.centered,p.slot.keep_near]
    have := Rail.span p.num
    simp only [near,Rail.a,Prod.fst_zero,Prod.snd_zero,abs_lt]
    omega
  have t : p.slot = q.slot := Slot.separated (u := 160) (by decide)
    ((((g p).flip.plus e).plus (g q)).mono (by decide))
  unfold a at e
  rw [t,q.slot.keep_near] at e
  exact ⟨t,Rail.separate e.1⟩

theorem unique (hk : 0 < k) (hl : 0 < l) (a : k ≤ 46) (b : l ≤ 46)
    (eq : p.point k = q.point l) : p=q ∧ k=l := by
  have t := p.short (show |k| < 47 by rw [abs_of_pos hk]; omega)
  rw [eq] at t
  obtain ⟨i,j⟩ := bands ((t.flip.plus (q.short
    (show |l| < 47 by rw [abs_of_pos hl]; omega))).mono (by decide))
  obtain ⟨s,u,g⟩ := p
  obtain ⟨r,v,f⟩ := q
  simp only at i j
  subst r v
  simp only [point,base,direction,add_right_inj] at eq
  cases g <;> cases f <;> cases e : choice s u <;> cases h : s.swap <;>
    simp [e,h,Pole.swap,Pole.ray] at eq ⊢ <;> omega

theorem eligible (p : Port) : mask (p.point 45).1 (p.point 45).2 := by
  unfold point base
  cases p.direction <;> cases p.left <;> simp [anchor,mask,Pole.ray]

theorem even (p : Port) : Trace.even (p.point 46) := by
  unfold point base
  cases p.direction <;> cases p.left <;> simp [anchor,Trace.even,Pole.ray] <;> omega

end Port
end VertexDecision.Trace
