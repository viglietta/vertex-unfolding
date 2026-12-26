import VertexDecision.DiskStrictClearWalk

noncomputable section
namespace VertexDecision.DiskStrict
open Flare DiskSection

theorem Panel.highest {P A B : V3} {t : ℝ} {g : V3 → V2}
    (h : Panel P P A B t g) (tp : 0 < t) :
    ∀ y ∈ sheet P P A B g, y.2 ≤ (g P).2 ∧ (y.2 = (g P).2 → y = g P) := by
  have lo : (g A).2 < (g P).2 := by linarith only [(h.inside P (.inl rfl)).2.2,tp]
  have hi := h.horizontal.symm.trans_lt lo
  have e : ∀ x ∈ g '' {x | lateralPanel P P A B x}, Exposed (0,1) (g P) x := by
    rintro _ ⟨x,w,rfl⟩
    simp only [Exposed,dot2,zero_mul,one_mul,zero_add]
    rcases w with rfl|rfl|rfl|rfl
    · exact ⟨le_rfl,fun _ => rfl⟩
    · exact ⟨le_rfl,fun _ => rfl⟩
    · exact ⟨lo.le,fun a => (lo.ne a).elim⟩
    · exact ⟨hi.le,fun a => (hi.ne a).elim⟩
  simpa only [sheet,Exposed,dot2,zero_mul,one_mul,zero_add] using exposed_hull e

def slot (o : Index) : Index ≃ Fin 14 × Bool := (Equiv.ofBijective (label o) (labels o)).symm

theorem slot_eq (o i : Index) : label o (slot o i) = i := (slot o).symm_apply_apply i

theorem slot_start (o : Index) : slot o o = (0,false) := by
  apply (labels o).1
  rw [slot_eq]
  have first : ∀ i, label i (0,false) = i := by decide
  exact (first o).symm

namespace Walk
variable {D : Type} {b : Batch D} {M : ℝ} {d : D} {o : Index} {z : V2}
    (s : Walk b M d o z)

def closed (f : DiskMap.Panel) :=
  let p := slot o f.2
  let k := s.part p.1
  if f.1 then (if p.2 then k.lastCap else k.firstCap) else k.face p.2

theorem elsewhere {i : Index} {f : DiskMap.Panel} (h : f ≠ DiskMap.side i) :
    s.closed f ⊆ s.other (slot o i) := by
  rintro x e
  rcases f with ⟨u,j⟩
  have sub {k : Piece} {a : Bool} (y : x ∈ if u then
      (if a then k.lastCap else k.firstCap) else k.face a) : x ∈ k.full := by
    cases u <;> cases a
    · exact .inl (.inl y)
    · exact .inr (.inr y)
    · exact .inl (.inr y)
    · exact .inr (.inl y)
  by_cases eq : (slot o j).1 = (slot o i).1
  · left
    change x ∈ if u then (if (slot o j).2 then (s.part (slot o j).1).lastCap else
      (s.part (slot o j).1).firstCap) else (s.part (slot o j).1).face (slot o j).2 at e
    rw [eq] at e
    cases u
    · have ne : (slot o j).2 ≠ (slot o i).2 :=
        fun y => h (Prod.ext rfl ((slot o).injective (Prod.ext eq y)))
      cases a : (slot o j).2 <;> cases b' : (slot o i).2 <;>
        simp only [a,b',Bool.false_eq_true,ite_false,ite_true] at e ne
      · exact (ne rfl).elim
      · exact .inl (.inl e)
      · exact .inr e
      · exact (ne rfl).elim
    cases a : (slot o j).2 <;> cases b' : (slot o i).2 <;>
      simp only [a,Bool.false_eq_true,ite_false,ite_true] at e
    · exact .inl (.inl e)
    · exact .inl (.inr e)
    · exact .inl (.inr e)
    · exact .inr e
  right
  exact ⟨_,eq,sub (a:=(slot o j).2) e⟩

structure Clearance (s : Walk b M d o z) (x : Index → V2) : Prop where
  placed : ∀ i, (s.part (slot o i).1).Corner b d i (slot o i).2 (x i)
  corner : ∀ i, x i ∈ s.closed (DiskMap.side i)
  highest : ∀ i, DiskMap.orig i = DiskMap.orig (next i) →
    ∀ y ∈ s.closed (DiskMap.side i), y.2 ≤ (x i).2 ∧ (y.2 = (x i).2 → y = x i)
  clear : ∀ i f, f ≠ DiskMap.side i → Disjoint (square (b.t d) (x i)) (s.closed f)
  apart : ∀ i j, i ≠ j → Disjoint (square (b.t d) (x i)) (square (b.t d) (x j))
  low : ∀ i, i ≠ o → ∀ y ∈ square (b.t d) (x i), y.2 < z.2

theorem clearance (big : 10000 ≤ M) (tp : 0 < b.t d) (m : b.MarginAt M d) :
    ∃ x, s.Clearance x := by
  choose x atX using fun i => s.has_joint (slot o i)
  have safeX (i) := s.safe big tp m (atX i)
  have placed (i) : (s.part (slot o i).1).Corner b d i (slot o i).2 (x i) := by
    have a := atX i
    unfold joint at a
    rwa [slot_eq] at a
  refine ⟨x,placed,fun i => (placed i).on_sheet,?_,
    fun i _ h => (safeX i).misses.mono_right (s.elsewhere h),
    fun i j ne => (safeX i).separate (safeX j) ((slot o).injective.ne ne),
    fun i ne => (safeX i).lower (fun e => ne ((slot o).injective (e.trans (slot_start o).symm)))⟩
  intro i e
  obtain ⟨g,f,_,_,target,eq⟩ := placed i
  have hit : (b.chart d).foot (next i) = (b.chart d).foot i := by
    rw [Chart.foot_eq,Chart.foot_eq]
    exact congrArg (b.chart d).anchor e.symm
  change ∀ y ∈ (s.part (slot o i).1).face (slot o i).2, _
  rw [← target,← eq,hit]
  rw [hit] at f
  exact f.highest tp

end Walk
end VertexDecision.DiskStrict

namespace VertexDecision.Cap.Pins.StripCore
open Flare DiskSection Outline
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {c : A.StripCore} {b : Batch (UnitDisk A.WallIndex c.sel)} {B : ℝ}

private theorem broad_enough {U E D : Type} {u : Fintype U} {e : Fintype E}
    {M δ B : ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {s : E}
    (a : @Shell.Clear U E D u e M δ walls rim s)
    {q : ℝ} {rank : D → ℝ} {b : Batch D} (valid : b.Valid M q walls rim rank)
    (f : Frames walls rim) (le : δ ≤ B) (d : D) (low : 4*M*B ≤ b.t d) :
    b.MarginAt M d := by
  have mp : 0 < M := by linarith only [valid.space.big]
  have far : 2*M*δ ≤ b.t d := by
    linarith only [low,mul_le_mul_of_nonneg_left le mp.le,mul_pos mp a.positive]
  exact valid.margins f a.positive a.small d far

theorem Scheduled.clearance (s : c.Scheduled B b) (large : 4*c.L ≤ B)
    (d : UnitDisk A.WallIndex c.sel) (o : Index) (z : V2) :
    ∃ (r : DiskStrict.Walk b c.M d o z) (x : Index → V2), r.Clearance x := by
  obtain ⟨r⟩ := s.strict_walk large d o z
  exact ⟨r,r.clearance s.1.1.space.big (s.1.1.positive d)
    (broad_enough c.ready.clear s.1.1 c.ready.core.frame large d (s.scale d))⟩

end
end VertexDecision.Cap.Pins.StripCore
