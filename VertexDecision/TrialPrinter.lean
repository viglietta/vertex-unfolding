import VertexDecision.TrialTip
import VertexDecision.TrialReach

namespace VertexDecision.DiskSection.Alg

open Cap Cap.Links Flare DiskArms Branches
variable {D E F : Type} [DecidableEq D] [DecidableEq E]

def tower : ℕ → Q
  | 0 => Q.read 1
  | k+1 => tower k * Q.read 2

theorem tower_cost (k : ℕ) : (tower k).cost = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (tower k).cost+1+1 = _
    omega

theorem tower_val (k : ℕ) : ((tower k).val:ℝ) = 2^k := by
  change (tower k).real = _
  induction k with
  | zero => simp [tower]
  | succ k ih => simp [tower,pow_succ,ih]

namespace Network
variable {N : Network D E} (h : N.Complete)

include h in
omit [DecidableEq E] in
theorem Complete.size [Fintype D] : N.nodes.length = Fintype.card D := by
  have eq : N.nodes.toFinset = Finset.univ := by ext; simp [h.all]
  rw [← List.toFinset_card_of_nodup h.once,eq,Finset.card_univ]

include h in
theorem Complete.positive (d : D) : 0 < N.depth d := by
  unfold depth
  split
  · omega
  · rename_i v _
    exact List.length_pos_of_mem (h.start v _)

include h in
theorem Complete.limit (d : D) : N.depth d ≤ N.nodes.length := by
  have nn : 0 < N.nodes.length := List.length_pos_of_mem (h.all d)
  unfold depth
  split
  · omega
  · rename_i v _
    change (N.flood v N.nodes.length).length ≤ _
    cases eq : N.nodes.length with
    | zero => omega
    | succ k =>
      rw [flood,Network.enlarge]
      exact le_trans (List.length_filter_le _ _) eq.le

end Network

structure Printer (D E : Type) where
  net : Network D E
  rows : Rows
  frames : D → Frame
  bits : ℕ

namespace Printer
variable (a : Printer D E)

def order (d : D) := (a.frames d).order
def exponent (d : D) := armBits a.bits+(a.net.nodes.length+30)*a.net.depth d
def height (d : D) := (tower (a.exponent d)).val
def point (d : D) := (a.frames d).draw a.rows (a.height d)
def index (d : D) := (a.frames d).tipIdx ((a.frames d).seam a.rows) (a.height d)

structure Spec (G : Links D E) (s : E) (walls : F → V3 → Prop)
    (rim : D → Fin 3 → V3) (rank : D → ℝ) (M q t : ℝ) : Prop where
  complete : a.net.Complete
  graph : a.net.G = G
  split : a.net.s = s
  represents : Covers a.rows walls
  base : ∀ d, (a.frames d).rim = rim d
  positions : ∀ d, ((a.frames d).rank:ℝ) = rank d
  scale : ∀ d, ((a.frames d).m:ℝ) = M
  count : ∀ d, ((a.frames d).q:ℝ) = q
  level : ∀ d, ((a.frames d).t:ℝ) = t

variable {a} {G : Links D E} {s : E} {walls : F → V3 → Prop} {rim : D → Fin 3 → V3}
    {rank : D → ℝ} {M q t : ℝ} (p : a.Spec G s walls rim rank M q t)

include p in
theorem Spec.tall (ht : SmallRat a.bits t) (d : D) : t < (a.height d:ℝ) := by
  rw [height,tower_val]
  exact diskHeight_high (ht.mono (show a.bits ≤ armBits a.bits by unfold armBits; omega))
    (p.complete.positive d) (d := a.net.nodes.length)

include p in
theorem Spec.height_eq [Fintype D] (m : Dock D E) (g : m.G = G) (e : m.s = s) (d : D) :
    (a.height d:ℝ) = diskHeight (armBits a.bits) (Fintype.card D) (m.depth d) := by
  rw [height,tower_val,exponent,p.complete.size,p.complete.agrees m (p.graph.trans g.symm)
      (p.split.trans e.symm)]
  rfl

include p in
theorem Spec.ready (sp : Spacing M q walls rim rank) (f : Frames walls rim)
    (tp : 0 < t) (ht : SmallRat a.bits t) (hM : SmallRat a.bits M)
    (hq : SmallRat a.bits q) (hr : ∀ d, SmallRat a.bits (rank d))
    (h : ∀ d i, SmallRat3 a.bits (rim d i)) (d : D) :
    ∃ c : Chart, Placed M q walls (rim d) (rank d) (a.order d) c ∧ c.Priced a.bits ∧
      (∀ i, embed (a.point d (some i)) = c.point t i) ∧
      c.Avoids t (c.candidate q (a.height d) (a.index d)) ∧
      embed (a.point d none) = c.candidate q (a.height d) (a.index d) := by
  obtain ⟨g,ok⟩ := sp.mounted d
  have r : Ready (a.frames d).m (a.frames d).q (a.frames d).rim g := by
    rwa [p.scale,p.count,p.base]
  have b : Frame.Border walls (a.frames d) :=
    ⟨f.planar,by rw [p.base]; exact f.neighbors d⟩
  have u := Frame.drawn r (by rw [p.scale]; exact sp.big) (by rw [p.count]; exact sp.many)
    (by rw [Frame.mid,p.count,p.positions]; exact center_bound (sp.index d).1 (sp.index d).2)
    b p.represents (by rw [p.level]; exact tp) (T := a.height d)
    (by rw [p.level]; exact p.tall ht d)
  rw [p.scale,p.count,p.base,p.positions,p.level] at u
  obtain ⟨c,v,e,pan,valid,top⟩ := u
  refine ⟨c,v,⟨?_,?_,?_⟩,pan,valid,top⟩
  · rw [v.exact]
    exact fun i => h d _
  · rwa [v.scale]
  · rw [e]
    have sixty : SmallRat 6 60 := by simpa using SmallRat.nat 60 (n:=6) (by decide)
    exact (((((SmallRat.two.mul (hr d)).sub hq).sub (SmallRat.one 0)).div
      (SmallRat.two.mul hq)).add
      ((SmallRat.nat ((a.frames d).seam a.rows).val (n:=2) (by omega)).div
        (sixty.mul hq))).mono (by omega)

end Printer
end VertexDecision.DiskSection.Alg
