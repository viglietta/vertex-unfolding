import VertexDecision.AtlasRoster

namespace VertexDecision.Trace.Build.Atlas
open Scan VertexDecision.Array

variable {n m L : ℕ} (Q : Fin m → Equation (Fin n))

def westAt (k : ℕ) : GridPieces k :=
  ⟨.inl (0,0),⟨(-7682,0),(westTile k).2.property⟩⟩

def host (p : Tap Q) : GridPieces (n+3*m) :=
  let h := hostAt (n+3*m) p.port.owns (Port.support p.use)
  ⟨h,⟨p.port.point 46,by
    rw [show node h = p.port.owns from hostAt_node _ _ _]
    exact Port.end_mem p.use⟩⟩

private theorem grid_eq {a b : GridPieces L} (h : a.1 = b.1) (g : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  change i = j at h
  subst i
  exact congrArg (Sigma.mk _) (Subtype.ext g)

theorem host_eq (p : Tap Q) : host Q p = p.host := by
  exact grid_eq (owner_eq_code Q p).symm rfl

def trunkAt (e : LatticeEdges L) : GridPieces L := ⟨e.1,(joints L designs (node e.1)).left e.2⟩
def crownAt (e : LatticeEdges L) : GridPieces L := ⟨e.1,(joints L designs (node e.1)).right e.2⟩

theorem trunk_eq (e : LatticeEdges L) : trunkAt e = trunk e := rfl
theorem crown_eq (e : LatticeEdges L) : crownAt e = crown e := rfl

def parentAt (p : Tap Q) (i : Branch p.kind p.left) : Main Q :=
  match Branch.parent i with
  | none => .inl (host Q p)
  | some j => .inr ⟨p,j⟩

def tied (e : Spine.Hinge (n+3*m)) (l : Bool) : Twigs Q := ⟨Tap.tie Q e l,Branch.tie l⟩

def left : Edges Q → Main Q
  | .inl e => .inl (trunkAt e)
  | .inr (.inl t) => parentAt Q t.1 t.2
  | .inr (.inr e) => .inr (tied Q e true)

def right : Edges Q → Main Q
  | .inl e => .inl (crownAt e)
  | .inr (.inl t) => .inr t
  | .inr (.inr e) => .inr (tied Q e false)

theorem left_eq (e : Edges Q) : left Q e = leftEnd Q e := by
  rcases e with i|⟨p,j⟩|k
  · rw [left,trunk_eq];rfl
  · rw [left,leftEnd,parentAt,grow,host_eq];rfl
  rfl

theorem right_eq (e : Edges Q) : right Q e = rightEnd Q e := by
  rcases e with i|⟨p,j⟩|k
  · rw [right,crown_eq];rfl
  · rfl
  rfl

def first : Edges Q → Socket
  | .inl e => .face (Build.direction (padAt (trunkAt e)) (padAt (crownAt e)))
  | .inr (.inl ⟨p,i⟩) => if Branch.parent i = none then .face (endIn p) else Branch.leave i
  | .inr (.inr _) => .tail

def last : Edges Q → Socket
  | .inl e => .face (Build.direction (padAt (crownAt e)) (padAt (trunkAt e)))
  | .inr (.inl ⟨_,i⟩) => Branch.enter i
  | .inr (.inr _) => .tail

theorem first_eq (e : Edges Q) : first Q e = leftFlag Q e := by
  rcases e with i|⟨p,j⟩|k
  · rw [first,trunk_eq,crown_eq];rfl
  · rfl
  rfl

theorem last_eq (e : Edges Q) : last Q e = rightFlag Q e := by
  rcases e with i|⟨p,j⟩|k
  · rw [last,trunk_eq,crown_eq];rfl
  · rfl
  rfl

end VertexDecision.Trace.Build.Atlas
