import VertexDecision.UniversalBarSocket
import VertexDecision.UniversalBody

noncomputable section
namespace VertexDecision.Universal.SocketBlock
open Flare Bar Bar.Node Relation

inductive Piece
  | rack (upper : Bool) (i : Node)
  | stick
  | cap
  deriving DecidableEq, Fintype

open Piece

def center (s : ℤ) (p : XY) (up : Bool) : XY :=
  if up then p + (0,1000000000*s) else p

theorem offset (s : ℤ) (p : XY) :
    realPt (center s p true) = realPt (center s p false) + units s • ((0,100):V2) := by
  apply Prod.ext <;> simp [center,realPt,units]
  ring

def post (up : Bool) (i : Node) : XY := if up then upside (joint i) else joint i

def controls : Bool → Node → List XY
  | false,i => keep i
  | true,arm b i => if i.val = 17 then upside (joint (arm b i)) :: upperFront b
    else (keep (arm b i)).map upside
  | true,i => (keep i).map upside

def corners (up : Bool) (i : Node) : List XY :=
  if i = stem then post up stem :: controls up i else controls up i

theorem size (up : Bool) (i : Node) : (corners up i).length ≤ 7 := by
  by_cases h : i = stem
  · subst i; cases up <;> decide
  rw [corners,ite_eq_right h]
  cases up
  · exact Bar.arity i
  cases i with
  | stem => contradiction
  | arm b j =>
    rw [controls]
    split
    · simp [upperFront]
    rw [List.length_map]
    exact Bar.arity _
  | _ => decide

theorem retained (up : Bool) (i : Node) (h : i ≠ stem) :
    post up i ∈ corners up i ∧ post up i ∈ corners up (parent i) := by
  cases i with
  | stem => contradiction
  | arm b j => cases up <;> cases b <;> fin_cases j <;> decide
  | _ => cases up <;> decide

def seam (s : ℤ) (p : XY) (up : Bool) (i : Node) : Pin Piece :=
  let q := point s (center s p up) (post up i)
  ⟨rack up (parent i),rack up i,q,q⟩

def weld (up : Bool) (i : Node) := (rack up (parent i),rack up i)

variable {s : ℤ} {k : ℝ}

def base (r : Mark s k) (p : XY) : Pin Piece :=
  ⟨rack false (arm true 17),stick,p,r.origin⟩

def tip (r : Mark s k) : Pin Piece := ⟨stick,cap,r.tip,0⟩

def board (r : Mark s k) (p : XY) : Board Piece where
  corners
    | rack up i => (corners up i).map (point s (center s p up))
    | stick => [r.origin,r.left,r.tip,r.right]
    | cap => [0,firstLeg s,lastLeg s]
  pins := base r p :: tip r :: (links.map (seam s p false) ++ links.map (seam s p true))
  welds := links.map (weld false) ++ links.map (weld true)

variable (r : Mark s k) (p : XY)

theorem counts : (board r p).pins.length = 78 ∧ (board r p).welds.length = 76 ∧
    ∀ i, ((board r p).corners i).length ≤ 7 := by
  refine ⟨by simp [board,links],by simp [board,links],?_⟩
  rintro (⟨up,i⟩|_|_)
  · simpa only [board,List.length_map] using size up i
  · simp [board]
  simp [board]

theorem list_seam (up : Bool) (i : Node) (h : i ≠ stem) : seam s p up i ∈ (board r p).pins := by
  refine .tail _ (.tail _ (List.mem_append.mpr ?_))
  cases up
  · exact .inl (List.mem_map_of_mem ((member i).mpr h))
  exact .inr (List.mem_map_of_mem ((member i).mpr h))

theorem list_weld (up : Bool) (i : Node) (h : i ≠ stem) : weld up i ∈ (board r p).welds := by
  apply List.mem_append.mpr
  cases up
  · exact .inl (List.mem_map_of_mem ((member i).mpr h))
  exact .inr (List.mem_map_of_mem ((member i).mpr h))

theorem classify {q : Pin Piece} (h : q ∈ (board r p).pins) :
    q = base r p ∨ q = tip r ∨ ∃ up i, i ≠ stem ∧ q = seam s p up i := by
  simp only [board,List.mem_cons,List.mem_append,List.mem_map,member] at h
  rcases h with e|e|⟨i,k,rfl⟩|⟨i,k,rfl⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr ⟨false,i,k,rfl⟩)
  exact .inr (.inr ⟨true,i,k,rfl⟩)

theorem marked (q : Pin Piece) (h : q ∈ (board r p).pins) :
    q.left ∈ (board r p).corners q.src ∧ q.right ∈ (board r p).corners q.dst := by
  rcases classify r p h with rfl|rfl|⟨up,i,k,rfl⟩
  · refine ⟨?_,by simp [board,base]⟩
    refine List.mem_map.mpr ⟨(0,0),by decide,?_⟩
    simp [base,center,point]
  · simp [board,tip]
  obtain ⟨a,b⟩ := retained up i k
  exact ⟨List.mem_map_of_mem b,List.mem_map_of_mem a⟩

end VertexDecision.Universal.SocketBlock
