import SingleCut.Main

namespace Bridge.Plan
open SingleCut SingleCut.Spokes
variable {ι J : Type} {s m : Nat}

inductive Vertex (ι J : Type) (s : Nat)
  | left | right | first | last
  | spacer (i : Fin s)
  | P (l : ι × Bool)
  | Q (l : ι × Bool)
  | Y (l : ι × Bool)
  | ordinary (j : J)

def owner (a : SingleCut.Column.Seats ι) (j : SingleCut.Column.Switches J) :
    Vertex ι J s → Bool
  | .left | .first => true
  | .P l => setting (a l) .P
  | .Q l => setting (a l) .Q
  | .ordinary i => j i
  | _ => false

def core : Vertex ι J s → Prop
  | .Y _ => False
  | _ => True

def root (b : Bool) : Vertex ι J s := if b then .left else .right

inductive Row (ι J : Type) (s : Nat)
  | outside (cut : Bool)
  | start | finish | support (i : Fin s)
  | link (x y : Vertex ι J s) (hx : core x) (hy : core y)
  | brace (l : ι × Bool)
  | pick (z : Site ι J) (b : Bool)

namespace Row
def ends : Row ι J s → Vertex ι J s × Vertex ι J s
  | .outside _ => (.left,.left)
  | .start => (.first,.left)
  | .finish => (.last,.right)
  | .support i => (.spacer i,.right)
  | .link x y _ _ => (x,y)
  | .brace l => (.Y l,.left)
  | .pick (.pair l .P) b => (.P l,root b)
  | .pick (.pair l .Q) b => (.Q l,root b)
  | .pick (.pair l .Y) b => (.Y l,if b then .P l else .Q l)
  | .pick (.ordinary i) b => (.ordinary i,root b)

def inside : Row ι J s → Prop
  | .outside _ => False
  | _ => True

def mark : Row ι J s → Bool
  | .outside cut => cut
  | .start | .finish | .support _ => true
  | _ => false

def index : Row ι J s → Option (Site ι J × Bool)
  | .pick z b => some (z,b)
  | _ => none

def selected (a : SingleCut.Column.Seats ι) (j : SingleCut.Column.Switches J)
    (r : Row ι J s) : Bool :=
  match r.index with
  | some (site,b) => bit a j site == b
  | none => r.mark

theorem coherent (a : SingleCut.Column.Seats ι) (j : SingleCut.Column.Switches J)
    (r : Row ι J s) (inside : r.inside) (cut : selected a j r = true) :
    owner a j r.ends.1 = owner a j r.ends.2 := by
  cases r with
  | outside => exact False.elim inside
  | start | finish | support => rfl
  | link | brace => contradiction
  | pick site b =>
    change (bit a j site == b) = true at cut
    have eq : bit a j site = b := eq_of_beq cut
    subst b
    cases site with
    | ordinary i => cases h : j i <;> simp [ends,owner,bit,h,root]
    | pair l p => cases p <;> cases h : a l <;> simp [ends,owner,bit,h,root,setting]

theorem neighbors (r : Row ι J s) (l : ι × Bool) (x : Vertex ι J s)
    (e : (r.ends.1 = .Y l ∧ r.ends.2 = x) ∨ (r.ends.1 = x ∧ r.ends.2 = .Y l)) :
    x = .left ∨ x = .P l ∨ x = .Q l := by
  cases r with
  | link u v hu hv =>
    change (u = .Y l ∧ v = x) ∨ (u = x ∧ v = .Y l) at e
    rcases e with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact False.elim hu
    · exact False.elim hv
  | pick z b =>
    cases z with
    | ordinary => cases b <;> simp [ends,root] at e
    | pair i p =>
      cases b <;> cases p <;> simp [ends,root] at e
      all_goals grind
  | _ => simp [ends] at e <;> grind
end Row

structure Table (ι J : Type) (s m : Nat) where
  row : Fin m → Row ι J s
  edge : Site ι J → Bool → Fin m
  spec : ∀ e z b, row e = .pick z b ↔ edge z b = e
  start : ∃ e, row e = .start

namespace Table
variable (t : Table ι J s m)
def layout : Layout ι J m where
  edge := t.edge
  lookup e := (t.row e).index
  fixed e := (t.row e).mark
  assigned z b := by rw [(t.spec _ z b).mpr rfl]; rfl
  covers e z b h := by
    apply (t.spec _ z b).mp
    cases eq : t.row e <;> simp [eq,Row.index] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl

def adj (x : Masks.Mask m) := Forest.cutAdj (fun i => (t.row i).ends.1)
  (fun i => (t.row i).ends.2) (fun i => (t.row i).inside) (fun i => x i = true)

theorem reached (a : SingleCut.Column.Seats ι) (j : SingleCut.Column.Switches J)
    {u v : Vertex ι J s} (p : Reach (t.adj (place t.layout a j)) u v) :
    owner a j u = owner a j v := by
  induction p with
  | refl => rfl
  | step e _ ih =>
    obtain ⟨i,ok,cut,h⟩ := e
    have eq := (t.row i).coherent a j ok cut
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact eq.trans ih
    · exact eq.symm.trans ih

theorem start_path (a : SingleCut.Column.Seats ι) (j : SingleCut.Column.Switches J) :
    Reach (t.adj (place t.layout a j)) .first .left := by
  obtain ⟨i,e⟩ := t.start
  refine .single ⟨i,?_,?_,Or.inl ?_⟩
  · simp [e,Row.inside]
  · change Row.selected a j (t.row i) = true
    rw [e]; rfl
  · simp [e,Row.ends]

theorem spoke (a : Masks.Mask m) (l : ι × Bool) (b : Bool)
    (bit : a (t.layout.edge (.pair l .P) b) = true) : t.adj a (.P l) (root b) := by
  refine ⟨t.edge (.pair l .P) b,?_,bit,Or.inl ?_⟩
  · simp [(t.spec _ (.pair l .P) b).mpr rfl,Row.inside]
  · simp [(t.spec _ (.pair l .P) b).mpr rfl,Row.ends]

end Table
end Bridge.Plan
