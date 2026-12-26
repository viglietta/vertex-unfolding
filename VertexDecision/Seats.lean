import VertexDecision.Patch

noncomputable section
namespace VertexDecision.Cap
open Patch
open scoped Classical

abbrev Seat (T P C : Type) := Outline.Ticket T P ⊕ Row × C × Bool × Fin 3

def assign : Row × Bool → (Bool × Bool) ⊕ Row × Bool
  | (0,false) => .inl (true,false)
  | (1,false) => .inl (true,true)
  | (2,false) => .inl (false,false)
  | (3,false) => .inr (1,true)
  | (4,false) => .inr (2,true)
  | (i,_) => .inr (i,false)

theorem assign_inj : Function.Injective assign := by
  have k : ∀ a b, assign a = assign b → a = b := by decide
  exact fun _ _ e => k _ _ e

def index : Socket → Fin 3
  | .inl _ => 0
  | .inr (_,k) => k

variable {V T P C : Type} {r : T}

namespace Outline
variable (L : Outline V T P) (special : P) (rim : Bool → P → Fin 3)

def location : Seat T P C → Fin 3 × Disk T P C
  | .inl t =>
    let h := L.atRim special rim t
    (h.1,along h.2)
  | .inr (k,i,_,j) => (j,Patch.tag k i)

theorem panel_reservation (C : Type) :
    ∃ num : Seat T P C → Fin 8,
      Function.Injective (fun x => (L.location special rim x,num x)) := by
  obtain ⟨panel,inj⟩ := L.reserve special rim
  let num : Seat T P C → Fin 8 := Sum.elim panel (fun p => if p.2.2.1 then 1 else 0)
  refine ⟨num,?_⟩
  rintro (t|⟨k,i,b,x⟩) (t'|⟨l,j,c,y⟩) e
  · have eq := Prod.mk.inj e
    have same : L.atRim special rim t = L.atRim special rim t' := by
      have h := eq.1
      simp [location,along] at h
      exact Prod.ext h.1 h.2
    exact congrArg Sum.inl (inj (Prod.ext same eq.2))
  · exact (tag_disjoint l j _ (congrArg Prod.snd (Prod.mk.inj e).1.symm)).elim
  · exact (tag_disjoint k i _ (congrArg Prod.snd (Prod.mk.inj e).1)).elim
  · have eq := Prod.mk.inj e
    have loc : (x,Patch.tag k i) = (y,Patch.tag (D := T) (P := P) l j) := eq.1
    have mk := Prod.mk.inj loc
    have same : b = c := by
      have hit : (if b then 1 else 0 : Fin 8) = if c then 1 else 0 := eq.2
      cases b <;> cases c <;> simp_all
    exact congrArg Sum.inr (Prod.ext (tag_inj mk.2).1 (Prod.ext (tag_inj mk.2).2 (Prod.ext same mk.1)))

variable (sel : Nonroot r → Fin 3)

abbrev Task (r : T) (P C : Type) :=
  (Join r P × Bool) ⊕ (Bool × P) ⊕ ((Row × Bool) × C)

def edgeOf : Task r P C → Edge r P C
  | .inl (.inl e,_) => along (interior e)
  | .inl (.inr p,_) => along (first p)
  | .inr (.inl (_,p)) => along (second p)
  | .inr (.inr ((k,_),i)) => Patch.tag k i

def endOf : Task r P C → Bool
  | .inl (_,b) => b
  | .inr (.inl (b,_)) => b
  | .inr (.inr ((_,b),_)) => b

def request : Edge r P C → Bool → Task r P C
  | .inl (.inl (.inl (.inl e))), b => .inl (.inl e,b)
  | .inl (.inl (.inl (.inr p))), b => .inl (.inr p,b)
  | .inl (.inl (.inr p)), b => .inr (.inl (b,p))
  | .inl (.inr (.inl i)), b => .inr (.inr ((0,b),i))
  | .inl (.inr (.inr (.inl i))), b => .inr (.inr ((1,b),i))
  | .inl (.inr (.inr (.inr i))), b => .inr (.inr ((2,b),i))
  | .inr (.inl i), b => .inr (.inr ((3,b),i))
  | .inr (.inr i), b => .inr (.inr ((4,b),i))

theorem request_eta (e : Edge r P C) (b : Bool) :
    edgeOf (request e b) = e ∧ endOf (request e b) = b := by
  rcases e with ((((i|p)|p)|(i|j|k))|(i|j)) <;> exact ⟨rfl,rfl⟩

def sideFlag : Join r P → Bool → Bool
  | .inl _,b => b
  | .inr _,b => !b

variable (order : Ordinary P sel → Bool)
variable (which : Ordinary P sel → Row → Bool → Bool)

def route : Task r P (Ordinary P sel) → Seat T P (Ordinary P sel)
  | .inl (j,b) => .inl (.inl (chosen sel j,sideFlag j b,false))
  | .inr (.inl (b,p)) => .inl (.inr (b,p))
  | .inr (.inr ((k,b),i)) =>
    match assign (k,b) with
    | .inl (a,d) => .inl (.inl (i.val,xor a (order i),d))
    | .inr (m,d) => .inr (m,i,d,index (port k b (which i k b)))

theorem side_flag_inj (j : Join r P) : Function.Injective (sideFlag j) := by
  cases j
  · exact fun _ _ h => h
  · intro b c h
    cases b <;> cases c <;> simp [sideFlag] at h ⊢

theorem route_injective : Function.Injective (route sel order which) := by
  rintro (⟨j,b⟩|⟨b,p⟩|⟨⟨k,b⟩,i⟩) (⟨l,d⟩|⟨d,q⟩|⟨⟨m,d⟩,u⟩) eq
  · simp [route] at eq
    obtain rfl := chosen_injective sel eq.1
    exact congrArg Sum.inl (Prod.ext rfl (side_flag_inj j eq.2))
  · cases eq
  · rw [route,route] at eq
    split at eq
    · have bad := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj eq))).1
      exact (u.property ⟨j,bad⟩).elim
    · cases eq
  · cases eq
  · exact congrArg Sum.inr (congrArg Sum.inl (Sum.inr.inj (Sum.inl.inj eq)))
  · rw [route,route] at eq
    split at eq <;> cases eq
  · rw [route,route] at eq
    split at eq
    · have bad := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj eq))).1
      exact (i.property ⟨l,bad.symm⟩).elim
    · cases eq
  · rw [route,route] at eq
    split at eq <;> cases eq
  · rw [route,route] at eq
    generalize x : assign (k,b) = s at eq
    generalize f : assign (m,d) = j at eq
    rcases s with ⟨a,w⟩|⟨a,w⟩ <;> rcases j with ⟨e,t⟩|⟨e,t⟩
    ·
      simp at eq
      obtain ⟨v,v',v''⟩ := eq
      obtain rfl := Subtype.ext v
      have ae : a = e := by
        cases h : order i <;> simp [h] at v' <;> exact v'
      have ke := assign_inj (x.trans ((congrArg Sum.inl (Prod.ext ae v'')).trans f.symm))
      exact congrArg Sum.inr (congrArg Sum.inr (Prod.ext ke rfl))
    · cases eq
    · cases eq
    · simp at eq
      have ke := assign_inj (x.trans
        ((congrArg Sum.inr (Prod.ext eq.1 eq.2.2.1)).trans f.symm))
      exact congrArg Sum.inr (congrArg Sum.inr (Prod.ext ke eq.2.1))

variable (G : Links T (Nonroot r))

abbrev TaskOf (P : Type) (sel : Nonroot r → Fin 3) := Task r P (Ordinary P sel)
abbrev Address (P : Type) (sel : Nonroot r → Fin 3) := Fin 3 × Disk T P (Ordinary P sel)

def visit (x : TaskOf P sel) : Address P sel :=
  L.location special rim (route sel order which x)

def assigned (e : Edge r P (Ordinary P sel)) (b : Bool) :=
  L.visit special rim sel order which (request e b)

theorem clipped_vertex (i : Ordinary P sel) (k : Row) (b : Bool) :
    let x : TaskOf P sel := Sum.inr (Sum.inr ((k,b),i))
    let τ := L.arranged special sel order i
    (Sum.inr (L.visit special rim sel order which x) : Point V T P (Ordinary P sel)) =
      put τ i (port k b (which i k b)) := by
  have all := (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) k
  rcases all with rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    simp [visit,route,assign,port,index,location,atRim,put,orig,arranged,Triangle.order,corner] <;>
    cases order i <;> simp

theorem clipped_face (i : Ordinary P sel) (k : Row) (b : Bool) :
    let τ := L.arranged special sel order i
    (Sum.inr (L.assigned special rim sel order which (Patch.tag k i) b) :
      Point V T P (Ordinary P sel)) ∈ (Patch.cycle k).map (put τ i) := by
  have eq : request (r := r) (P := P) (Patch.tag k i) b =
      .inr (.inr ((k,b),i)) := by
    have all := (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) k
    rcases all with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [assigned,eq]
  exact List.mem_map.mpr ⟨_,port_mem k b (which i k b),
    (L.clipped_vertex special rim sel order which i k b).symm⟩

theorem intact_face (j : Join r P) (b : Bool) :
    let τ := L.roof special (chosen sel j)
    (Sum.inr (L.visit special rim sel order which (.inl (j,b))) :
      Point V T P (Ordinary P sel)) ∈ [corner (.inr τ.a),corner (.inr τ.b),corner τ.c] := by
  rcases j with e|p <;> cases b <;> simp [visit,route,sideFlag,location,atRim,corner]

theorem wall_vertex (p : P) (b : Bool) :
    L.assigned special rim sel order which (along (second p)) b =
      ((rim b p), along (if b then second p else first p)) := by rfl

theorem endpoints (hit : L.Hits G sel) (x : TaskOf P sel) :
    let H := L.structureGraph special G sel order
    (L.visit special rim sel order which x).2 =
      if endOf x then H.right (edgeOf x) else H.left (edgeOf x) := by
  rcases x with ⟨e|p,b⟩|⟨b,p⟩|⟨⟨k,b⟩,i⟩
  · have adj := L.chosen_triangle special G sel hit (.inl e)
    cases b <;> simp only [visit,route,sideFlag,location,atRim,adj,tag,remote,hub,
      endOf,edgeOf,Bool.false_eq_true,ite_false,ite_true]
    · rw [(hit e).2.2]
      rfl
    · rw [← (hit e).1]
      rfl
  · have adj := L.chosen_triangle special G sel hit (.inr p)
    cases b <;> simp only [visit,route,sideFlag,location,atRim,adj,tag,remote,hub,
      endOf,edgeOf,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] <;> rfl
  · cases b <;> rfl
  · have all := (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) k
    rcases all with rfl|rfl|rfl|rfl|rfl <;> cases b <;> try rfl
    all_goals
      simp [visit,route,assign,location,atRim,endOf,edgeOf,Patch.tag,structureGraph,
        net,Links.attach,nearParent,xMark,uMark,zMark,A,B,arranged,Triangle.order]
      cases order i <;> simp [along]

theorem seat_plan (hit : L.Hits G sel) :
    ∃ num : Edge r P (Ordinary P sel) × Bool → Fin 8,
      let addr := L.assigned special rim sel order which
      let H := L.structureGraph special G sel order
      Function.Injective (fun e => (addr e.1 e.2,num e)) ∧
      ∀ e, (addr e false).2 = H.left e ∧ (addr e true).2 = H.right e := by
  obtain ⟨num,inject⟩ := L.panel_reservation special rim (Ordinary P sel)
  refine ⟨fun e => num (route sel order which (request e.1 e.2)),?_,?_⟩
  · rintro ⟨e,b⟩ ⟨f,c⟩ eq
    have h : request e b = request f c := route_injective sel order which (inject eq)
    have u := request_eta e b
    have v := request_eta f c
    rw [h,v.1,v.2] at u
    exact Prod.ext u.1.symm u.2.symm
  · intro e
    have hb (b : Bool) := L.endpoints special rim sel order which G hit (request e b)
    constructor
    · have q := hb false
      rw [(request_eta e false).1,(request_eta e false).2] at q
      exact q
    · have q := hb true
      rw [(request_eta e true).1,(request_eta e true).2] at q
      exact q

end Outline
end VertexDecision.Cap
