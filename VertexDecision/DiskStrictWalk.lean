import VertexDecision.DiskStrictBlock

noncomputable section
namespace VertexDecision.DiskStrict
open Flare Branches DiskSection

structure Piece where
  a : V2
  p : V2
  w : V2
  q : V2
  c : V2
  u : V2
  v : V2
  S : Set V2
  T : Set V2
  path : Block a p w q c u v S T

namespace Piece

def firstCap (s : Piece) := Tri s.w s.p s.u
def lastCap (s : Piece) := Tri s.w s.q s.v
def full (s : Piece) := (s.S ∪ s.firstCap) ∪ (s.lastCap ∪ s.T)
def after (s : Piece) := s.firstCap ∪ s.lastCap ∪ s.T
def before (s : Piece) := s.S ∪ s.firstCap ∪ s.lastCap

theorem bounds (s : Piece) : Span s.a s.c s.full := s.path.inside

theorem follows {s t : Piece} (e : s.c = t.a) :
    s.full ∩ t.full = {s.c} ∧ s.T ∩ t.S = {s.c} ∧
      Disjoint s.before t.full ∧ Disjoint s.full t.after := by
  have right := t.bounds
  rw [← e] at right
  have pair := s.bounds.meets right
  have ab := Set.disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s.before → x ∈ t.full → False from
    fun x h k => (s.path.last x h).not_ge (right.left x k).1)
  have bc := Set.disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s.full → x ∈ t.after → False from
    fun x h k => (t.path.first x k).not_ge (e ▸ (s.bounds.right x h).1))
  refine ⟨pair,Set.Subset.antisymm ?_ ?_,ab,bc⟩
  · rintro x ⟨h,k⟩
    exact pair ▸ (show x ∈ s.full ∩ t.full from ⟨.inr (.inr h),.inl (.inl k)⟩)
  · apply Set.singleton_subset_iff.mpr
    have hit := Set.ext_iff.mp pair s.c |>.mpr rfl
    obtain ⟨l,r⟩ := hit
    constructor
    · rcases l with a|b|c
      · exact (Set.disjoint_left.mp ab (.inl a) r).elim
      · exact (Set.disjoint_left.mp ab (.inr b) r).elim
      · exact c
    rcases r with (a|b)|c
    · exact a
    · exact (Set.disjoint_left.mp bc l (.inl (.inl b))).elim
    rcases c with a|b
    · exact (Set.disjoint_left.mp bc l (.inl (.inr a))).elim
    · exact (Set.disjoint_left.mp bc l (.inr b)).elim

variable {D : Type} (b : Batch D) (M : ℝ) (d : D) (i : Index) (s : Piece)

def Realizes :=
  let j := next i
  (∃ g : V3 → V2, Panel ((b.chart d).foot i) ((b.chart d).foot j) (b.low d i)
      (b.high d i) (b.t d) g ∧
      g (b.low d i) = s.a ∧ g (b.high d i) = s.p ∧
      sheet ((b.chart d).foot i) ((b.chart d).foot j) (b.low d i) (b.high d i) g = s.S) ∧
  (∃ g : V3 → V2, Panel ((b.chart d).foot j) ((b.chart d).foot (next j)) (b.low d j)
      (b.high d j) (b.t d) g ∧
      g (b.low d j) = s.q ∧ g (b.high d j) = s.c ∧
      sheet ((b.chart d).foot j) ((b.chart d).foot (next j)) (b.low d j) (b.high d j) g = s.T) ∧
  (∃ h, 500*M*b.t d < h ∧ diagonal s.p h = s.w ∧ diagonal s.p (2*h) = s.q) ∧
  Join (b.low d i) (b.high d i) (b.high d j) (b.W d) s.p s.w s.q s.u s.v

end Piece

def start (o : Index) (k : ℕ) := (⟨(o.val+2*k)%28,Nat.mod_lt _ (by decide)⟩ : Index)

theorem advance (o : Index) (k : ℕ) : start o (k+1) = next (next (start o k)) := by
  apply Fin.ext
  simp [start,next,Fin.val_add,Index]
  omega

def label (o : Index) (i : Fin 14 × Bool) :=
  if i.2 then next (start o i.1.val) else start o i.1.val

theorem labels (o : Index) : Function.Bijective (label o) := by
  have base : ∀ i j, label 0 i = label 0 j → i=j := by decide
  have trans (i) : label o i = o + label 0 i := by
    apply Fin.ext
    unfold label
    split <;> simp [start,next,Index,Fin.val_add]
    omega
  have inj : Function.Injective (label o) := by
    intro i j e
    rw [trans,trans] at e
    exact base i j (add_left_cancel e)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp [Index]⟩

structure Walk {D : Type} (b : Batch D) (M : ℝ) (d : D) (o : Index) (z : V2) where
  part : Fin 14 → Piece
  first : (part 0).a = z
  fits : ∀ i, (part i).Realizes b M d (start o i.val)
  link : ∀ i j, i.val+1 = j.val → (part i).c = (part j).a
  gap : ∀ i j, i.val+1 < j.val → Disjoint (part i).full (part j).full

theorem chain {D : Type} {b : Batch D} {M : ℝ} {d : D}
    (one : ∀ i z, ∃ s : Piece, s.Realizes b M d i ∧ s.a = z)
    (o : Index) (z : V2) : Nonempty (Walk b M d o z) := by
  choose F valid place using one
  let a := Nat.rec (motive := fun _ => V2) z (fun k x => (F (start o k) x).c)
  let s := fun k => F (start o k) (a k)
  have eq (k) : (s k).a = a k := place _ _
  have endpt (k) : (s k).c = a (k+1) := rfl
  have inc : StrictMono (fun k => (a k).1) := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (eq k) ▸ (s k).bounds.width
  exact ⟨⟨fun i => s i.val,eq 0,fun i => valid _ _,
    fun i j e => (endpt i.val).trans ((congrArg a e).trans (eq j.val).symm),
    fun i j e => (s i.val).bounds.apart (s j.val).bounds (by
      rw [endpt,eq]
      exact inc e)⟩⟩

end VertexDecision.DiskStrict
