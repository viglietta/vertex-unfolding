import VertexDecision.MapFlags
import VertexDecision.Skeleton

noncomputable section
namespace VertexDecision.Trace.Build
open VertexDecision.Array
open scoped Classical

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)}

def signed {X : Type} (i : X) (b : Bool) : X ⊕ X := if b then .inl i else .inr i

def atSide {U K : Type} (G : Cap.Links U K) (i : K) (b : Bool) : U :=
  if b then G.left i else G.right i

theorem both_unique {U K : Type} {G : Cap.Links U K} (t : G.Tree)
    {i j : K} {b c : Bool} (one : atSide G i b = atSide G j c)
    (two : atSide G i (!b) = atSide G j (!c)) : i=j ∧ b=c := by
  by_cases e : i=j
  · subst j
    have ne : G.left i ≠ G.right i := by
      intro h
      apply t.2 i
      rw [h]
    cases b <;> cases c <;> simp_all [atSide,eq_comm]
  exfalso
  apply t.2 i
  have a := Relation.ReflTransGen.single ((G.erase i).edge ⟨j,Ne.symm e⟩)
  have g : Relation.ReflTransGen (G.erase i).Adj (G.left j) (G.right j) := a
  cases b <;> cases c <;> simp [atSide] at one two <;> rw [one,two]
  all_goals first | exact g | exact (G.erase i).reverse g

abbrev PadEdge {L : ℕ} (v : Spine.Body L) := Edge L designs (node v)
def lattice {L : ℕ} (v : Spine.Body L) := joints L designs (node v)

abbrev Dart (Q : Fin m → Equation (Fin n)) := Edges Q ⊕ Edges Q

def latticeDart (Q : Fin m → Equation (Fin n)) (v : Spine.Body (n+3*m)) (e : PadEdge v)
    (b : Bool) : Dart Q := signed (.inl ⟨v,e⟩) b

def growthDart (p : Tap Q) (i : Branch p.kind p.left) (b : Bool) : Dart Q :=
  signed (.inr (.inl ⟨p,i⟩)) b

def hingeDart (Q : Fin m → Equation (Fin n)) (e : Spine.Hinge (n+3*m)) (b : Bool) : Dart Q :=
  signed (.inr (.inr e)) b

inductive GridHit (Q : Fin m → Equation (Fin n)) (g : GridPieces (n+3*m)) :
    Socket → Dart Q → Prop
  | internal (e : PadEdge g.1) (b : Bool) (eq : atSide (lattice g.1) e b = g.2) :
      GridHit Q g (.face (direction (padAt g) (atSide (lattice g.1) e (!b)).val))
        (latticeDart Q g.1 e b)
  | external (p : Tap Q) (eq : p.host = g) :
      GridHit Q g (.face (endIn p)) (growthDart p (Branch.start _ _) true)

inductive LimbHit (p : Tap Q) (i : Branch p.kind p.left) : Socket → Dart Q → Prop
  | incoming : LimbHit p i (Branch.enter i) (growthDart p i false)
  | outgoing (j : Branch p.kind p.left) (h : Branch.parent j = some i) :
      LimbHit p i (Branch.leave j) (growthDart p j true)
  | tie (e : Spine.Hinge (n+3*m)) (b : Bool) (eq : Tap.endAt Q e b = ⟨p,i⟩) :
      LimbHit p i .tail (hingeDart Q e b)

def Hit (Q : Fin m → Equation (Fin n)) : Main Q → Socket → Dart Q → Prop
  | .inl g => GridHit Q g
  | .inr ⟨p,i⟩ => LimbHit p i

def socket (Q : Fin m → Equation (Fin n)) : Dart Q → Socket :=
  Sum.elim (leftFlag Q) (rightFlag Q)

theorem covered (Q : Fin m → Equation (Fin n)) (t : Dart Q) :
    Hit Q ((graph Q).endAt t) (socket Q t) t := by
  rcases t with (a|⟨p,i⟩|e)|(a|⟨p,i⟩|e)
  · exact GridHit.internal (Q := Q) (g := trunk a) a.2 true rfl
  · simp only [Cap.Links.endAt,graph,Sum.elim_inl,leftEnd,grow,socket,leftFlag]
    cases e : Branch.parent i with
    | none =>
      simp only [ite_true,Hit]
      rw [(Branch.root _).mp e]
      exact GridHit.external p rfl
    | some j =>
      simp only [reduceCtorEq,ite_false,Hit]
      exact LimbHit.outgoing i e
  · exact LimbHit.tie (p := Tap.tie Q e true) (i := Branch.tie true) e true rfl
  · exact GridHit.internal (Q := Q) (g := crown a) a.2 false rfl
  · exact LimbHit.incoming (p := p) (i := i)
  · exact LimbHit.tie (p := Tap.tie Q e false) (i := Branch.tie false) e false rfl

theorem lattice_step {L : ℕ} {v : Spine.Body L} (e : PadEdge v) (b : Bool) :
    step (atSide (lattice v) e b).val (atSide (lattice v) e (!b)).val := by
  have g := step_grid ⟨v,e⟩
  cases b
  · change step (padAt (crown ⟨v,e⟩)) (padAt (trunk ⟨v,e⟩))
    simpa [step,abs_sub_comm] using g
  · exact g

private theorem actual {g : GridPieces (n+3*m)} {e : PadEdge g.1} {b : Bool}
    (a : atSide (lattice g.1) e b = g.2) :
    advance (padAt g) (direction (padAt g) (atSide (lattice g.1) e (!b)).val) =
      (atSide (lattice g.1) e (!b)).val :=
  dir_step (by have h := lattice_step e b; rw [a] at h; exact h)

private theorem different {g : GridPieces (n+3*m)} {e : PadEdge g.1} {b : Bool}
    {p : Tap Q} (a : atSide (lattice g.1) e b = g.2) (u : p.host=g)
    (eq : direction (padAt g) (atSide (lattice g.1) e (!b)).val = endIn p) : False := by
  subst g
  have t := actual a
  rw [eq] at t
  have k : p.port.point 45 = (atSide (lattice p.host.1) e (!b)).val :=
    (dir_step (tap_step p)).symm.trans t
  exact p.port.unused (by decide : |(45:ℤ)| < 46) (k.symm ▸ (atSide (lattice p.host.1) e (!b)).property)

theorem grid_unique {g : GridPieces (n+3*m)} {s t : Socket} {i j : Dart Q}
    (x : GridHit Q g s i) (y : GridHit Q g t j) (e : s = t) : i=j := by
  cases x with
  | internal a b h =>
    cases y with
    | internal c d u =>
      have k := actual h
      rw [Socket.face.inj e,actual u] at k
      obtain ⟨rfl,rfl⟩ := both_unique (G := lattice g.1) (selected_tree _ _ _) (h.trans u.symm)
        (Subtype.ext k.symm)
      rfl
    | external p v => exact (different h v (Socket.face.inj e)).elim
  | external p v =>
    cases y with
    | internal a b h => exact (different h v (Socket.face.inj e.symm)).elim
    | external q u =>
      have eq : p.port.point 46 = q.port.point 46 := congrArg padAt (v.trans u.symm)
      obtain rfl := Tap.unique (Port.unique (by decide) (by decide) (by decide) (by decide) eq).1
      rfl

private theorem end_reserve {p : Tap Q} {i : Branch p.kind p.left} {e : Spine.Hinge (n+3*m)}
    {b : Bool} (h : Tap.endAt Q e b = ⟨p,i⟩) (a : Branch p.kind p.left) :
    Branch.leave a ≠ .tail ∧ Branch.enter a ≠ .tail := by
  have eq : Tap.tie Q e b = p := congrArg Sigma.fst h
  subst p
  exact Branch.reserved

theorem limb_unique {p : Tap Q} {a : Branch p.kind p.left} {s t : Socket} {i j : Dart Q}
    (x : LimbHit p a s i) (y : LimbHit p a t j) (e : s=t) : i=j := by
  cases x with
  | incoming =>
    cases y with
    | incoming => rfl
    | outgoing b h => exact (Branch.clear h e.symm).elim
    | tie k b u => exact ((end_reserve u a).2 e).elim
  | outgoing b h =>
    cases y with
    | incoming => exact (Branch.clear h e).elim
    | outgoing c u =>
      obtain rfl := Branch.no_repeat (h.trans u.symm) e
      rfl
    | tie k c u => exact ((end_reserve u b).1 e).elim
  | tie k b u =>
    cases y with
    | incoming => exact ((end_reserve u a).2 e.symm).elim
    | outgoing c _ => exact ((end_reserve u c).1 e.symm).elim
    | tie l c v =>
      obtain ⟨rfl,rfl⟩ := Tap.tie_inj (congrArg Sigma.fst (u.trans v.symm))
      rfl

theorem unique (Q : Fin m → Equation (Fin n)) (i j : Dart Q)
    (g : (graph Q).endAt i = (graph Q).endAt j) (h : socket Q i = socket Q j) : i=j := by
  have a := covered Q i
  have b := covered Q j
  rw [g] at a
  cases e : (graph Q).endAt j <;> rw [e] at a b
  · exact grid_unique a b h
  · exact limb_unique a b h

def skeleton (Q : Fin m → Equation (Fin n)) {s k : ℝ} (r : Scale s k) :
    Skeleton (Main Q) (Edges Q) :=
  ⟨graph Q,tree Q,describe Q k,describe_ok Q r,socket Q,unique Q,matching Q k⟩

end VertexDecision.Trace.Build
