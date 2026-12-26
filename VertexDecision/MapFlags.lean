import VertexDecision.MainTree

noncomputable section
namespace VertexDecision.Trace.Build
open VertexDecision.Array Lock.Plate
open scoped Classical

variable {n m L : ℕ} {s k : ℝ} {p q : Pt} {Q : Fin m → Equation (Fin n)}

def direction (p q : Pt) : Pole :=
  if p.1 < q.1 then .right else if q.1 < p.1 then .left
  else if p.2 < q.2 then .top else .bottom

def advance (p : Pt) : Pole → Pt
  | .top => (p.1,p.2+1)
  | .bottom => (p.1,p.2-1)
  | .right => (p.1+1,p.2)
  | .left => (p.1-1,p.2)

theorem dir_step (h : step p q) : advance p (direction p q) = q := by
  simp only [step,abs_eq_max_neg] at h
  unfold direction
  split_ifs <;> apply Prod.ext <;> simp only [advance] <;> omega

theorem dir_back (p : Pt) (w : Pole) : direction p (advance p w) = w := by
  cases w <;> simp [direction,advance,show ¬ p.2 < p.2 - 1 by omega]

def padAt (g : GridPieces L) : Pt := g.2.val
def endIn (p : Tap Q) := direction (p.port.point 46) (p.port.point 45)

def latticeDesc (Q : Fin m → Equation (Fin n)) (g : GridPieces (n+3*m)) : Descriptor :=
  let l := adapt (n+3*m) (active Q) (node g.1) (padAt g)
  .tile (l (advance (padAt g) .bottom)) (l (advance (padAt g) .right))
    (l (advance (padAt g) .top)) (l (advance (padAt g) .left))

theorem label_grid (g : GridPieces (n+3*m)) (w : Pole) :
    (latticeDesc Q g).label w =
      adapt (n+3*m) (active Q) (node g.1) (padAt g) (advance (padAt g) w) := by
  cases w <;> rfl

theorem bond_grid (g : GridPieces (n+3*m)) (w : Pole) :
    (latticeDesc Q g).bonded w = true ↔
      patch (n+3*m) (active Q) (node g.1) (padAt g) (advance (padAt g) w) := by
  rw [Descriptor.bonded,label_grid]
  simp [adapt,marking,Label.bond]
  split_ifs <;> simp_all

def Device.test : Device → Test
  | .check t => t
  | _ => .zero

def Device.long : Device → Bool
  | .bar long => long
  | _ => false

def Tap.rise (p : Tap Q) (k : ℝ) := p.dev.test.rise k
def Tap.skew (p : Tap Q) := p.dev.test.skew

def describe (Q : Fin m → Equation (Fin n)) (k : ℝ) : Main Q → Descriptor
  | .inl g => latticeDesc Q g
  | .inr ⟨p,i⟩ => Branch.desc (p.rise k) p.skew p.dev.long i

theorem describe_ok (Q : Fin m → Equation (Fin n)) (r : Scale s k) (w : Main Q) :
    (describe Q k w).admissible := by
  rcases w with g|⟨p,i⟩
  · exact adapt.allowed _ g.2.property
  · apply Branch.ok
    · unfold Tap.rise
      cases p.dev.test <;> simp only [Test.rise,abs_le] <;> constructor <;>
        linarith [r.positive,r.tiny]
    · unfold Tap.skew
      cases p.dev.test <;> norm_num [Test.skew]

def leftFlag (Q : Fin m → Equation (Fin n)) : Edges Q → Socket
  | .inl e => .face (direction (padAt (trunk e)) (padAt (crown e)))
  | .inr (.inl ⟨p,i⟩) => if Branch.parent i = none then .face (endIn p) else Branch.leave i
  | .inr (.inr _) => .tail

def rightFlag (Q : Fin m → Equation (Fin n)) : Edges Q → Socket
  | .inl e => .face (direction (padAt (crown e)) (padAt (trunk e)))
  | .inr (.inl ⟨_,i⟩) => Branch.enter i
  | .inr (.inr _) => .tail

def atEnd (Q : Fin m → Equation (Fin n)) : Edges Q ⊕ Edges Q → Main Q × Socket
  | .inl e => ((graph Q).left e,leftFlag Q e)
  | .inr e => ((graph Q).right e,rightFlag Q e)

theorem step_grid (e : LatticeEdges L) : step (padAt (trunk e)) (padAt (crown e)) := by
  simp only [padAt,trunk,crown]
  exact (make L designs (node e.1)).2 e.2

theorem tap_step (p : Tap Q) : step (p.port.point 46) (p.port.point 45) := by
  have h := p.port.next 45
  simp only [step,show (45:ℤ)+1=46 by decide,abs_sub_comm] at h ⊢
  exact h

theorem end_label (p : Tap Q) : (latticeDesc Q p.host).label (endIn p) = .double := by
  rw [label_grid]
  change adapt _ _ (node p.owner) (p.port.point 46)
    (advance (p.port.point 46) (direction (p.port.point 46) (p.port.point 45))) = _
  rw [p.owner_eq,dir_step (tap_step p)]
  exact adapt.new p.live p.use

theorem lattice_pair (Q : Fin m → Equation (Fin n)) (e : LatticeEdges (n+3*m)) :
    Matched (latticeDesc Q (trunk e)) (latticeDesc Q (crown e))
      (leftFlag Q (.inl e)) (rightFlag Q (.inl e)) := by
  have h := step_grid e
  have r : step (padAt (crown e)) (padAt (trunk e)) := by
    simpa [step,abs_sub_comm] using h
  have a := (trunk e).2.property
  have b := (crown e).2.property
  let A := tilesOf (n+3*m) designs (node e.1)
  have u : A.bond (padAt (trunk e)) (padAt (crown e)) := by
    simp only [padAt,trunk,crown,A]
    exact (selected ((joints (n+3*m) designs (node e.1)).left e.2)
      ((joints (n+3*m) designs (node e.1)).right e.2)).mpr
      ((joints (n+3*m) designs (node e.1)).edge e.2)
  simp only [leftFlag,rightFlag,Matched,Descriptor.bonded,Descriptor.owns,label_grid,dir_step h,dir_step r]
  have i : ∀ x, adapt (n+3*m) (active Q) (node (trunk e).1) x (padAt (crown e)) =
      A.mark x (padAt (crown e)) := fun _ => adapt.old b
  have j : ∀ x, adapt (n+3*m) (active Q) (node (crown e).1) x (padAt (trunk e)) =
      A.mark x (padAt (trunk e)) := fun _ => adapt.old a
  rw [i,j]
  refine ⟨(A.ready _ _).mpr u,(A.ready _ _).mpr (A.symm _ _ u),?_⟩
  have eq := A.owner u
  intro same
  rw [same] at eq
  simp at eq

theorem matching (Q : Fin m → Equation (Fin n)) (k : ℝ) (e : Edges Q) :
    Matched (describe Q k ((graph Q).left e)) (describe Q k ((graph Q).right e))
      (leftFlag Q e) (rightFlag Q e) := by
  rcases e with a|⟨p,i⟩|e
  · exact lattice_pair Q a
  · simp only [graph,leftEnd,rightEnd,grow,leftFlag,rightFlag]
    cases h : Branch.parent i with
    | none =>
      rw [(Branch.root i).mp h]
      simp only [describe,Branch.start,Branch.enter,Branch.desc,ite_true,Matched,Descriptor.bonded,
        Descriptor.owns,end_label]
      exact ⟨rfl,rfl,by change true ≠ false; decide⟩
    | some j =>
      simp only [reduceCtorEq,ite_false]
      exact Branch.matched _ _ _ h
  · exact ⟨rfl,rfl⟩

end VertexDecision.Trace.Build
