import VertexDecision.AtlasPath

namespace VertexDecision.Trace.Build.Atlas
open Scan Tilt

structure Book (I J : Type) where
  corners : I → List J
  after : I → J → J → Bool
  before : I → J → J → Bool
  xy : I → Bool → J → J → P2

structure Input (I J : Type) where
  root : ℕ
  seed : J
  roster : List (ℕ × I)
  arcs : State ℕ (J × J)
  fuel : ℕ

structure Panel (J : Type) where
  owner : ℕ
  depth : ℕ
  prev : ℕ
  entry : J
  port : J

structure Corner (J : Type) where
  owner : ℕ
  name : J
  next : Option J
  prior : Option J
  xy : P2

structure Output (J : Type) where
  tree : List (Panel J)
  localPos : List (Corner J)

variable {I J : Type} (b : Book I J) (a : Input I J)

def seek (p : J → Bool) : List J → Option J × ℕ
  | [] => (none,1)
  | t :: ts =>
    if p t then (some t,1) else
    let x := seek p ts
    (x.1,x.2+1)

theorem seek_eq (p : J → Bool) (l : List J) :
    (seek p l).1 = l.find? p ∧ (seek p l).2 ≤ l.length+1 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    rw [seek,List.find?_cons,List.length_cons]
    cases p i
    · exact ⟨ih.1,Nat.succ_le_succ ih.2⟩
    exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩

def corner (i : I) (u : ℕ) (entry x : J) :=
  let f := seek (b.after i x) (b.corners i)
  let g := seek (b.before i x) (b.corners i)
  let q := b.xy i (decide (u = a.root)) entry x
  (Corner.mk u x f.1 g.1 q,6+f.2+g.2)

def page (l : State ℕ (J × J)) (r : ℕ × I) :=
  let d := guide a.root (a.seed,a.seed) l r.1
  let p := Panel.mk r.1 d.1 d.2.1 d.2.2.1 d.2.2.2
  let t := (b.corners r.2).map (corner b a r.2 r.1 p.entry)
  ((p,t.map Prod.fst),l.length+7+(t.map Prod.snd).sum)

def build : Output J × ℕ :=
  let t := run a.root a.arcs a.fuel
  let z := a.roster.map (page b a t.1)
  (⟨z.map (fun x => x.1.1),z.flatMap (fun x => x.1.2)⟩,
    t.2 + a.arcs.length + (z.map Prod.snd).sum)

theorem sum_bound {X : Type} (l : List X) (f : X → ℕ) (m : ℕ) (h : ∀ i ∈ l, f i ≤ m) :
    (l.map f).sum ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*m)]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih (fun x t => h x (List.mem_cons_of_mem _ t)))

theorem page_time (l : State ℕ (J × J)) (r : ℕ × I) (len : (b.corners r.2).length ≤ 18) :
    (page b a l r).2 ≤ l.length+7+18*44 := by
  dsimp only [page]
  rw [List.map_map]
  apply Nat.add_le_add_left
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
  apply sum_bound
  intro i _
  dsimp only [Function.comp_apply,corner]
  have h := (seek_eq (b.after r.2 i) (b.corners r.2)).2
  have g := (seek_eq (b.before r.2 i) (b.corners r.2)).2
  omega

def cost (p e k : ℕ) := e*(2*k*k)+e+p*(k+7+18*44)

theorem timed (len : ∀ r ∈ a.roster, (b.corners r.2).length ≤ 18) :
    (build b a).2 ≤ cost a.roster.length a.arcs.length a.fuel := by
  let g := run a.root a.arcs a.fuel
  have e := run_spec a.root a.arcs a.fuel
  have m : g.1.length ≤ a.fuel := by
    rw [show g.1 = _ from e.1]
    exact depth_bound _ _ _
  dsimp only [build,cost]
  rw [List.map_map]
  refine Nat.add_le_add (Nat.add_le_add e.2 le_rfl) (sum_bound _ _ _ ?_)
  intro r k
  exact (page_time b a g.1 r (len r k)).trans
    (Nat.add_le_add_right (Nat.add_le_add_right m _) _)

theorem tree_mem (p : Panel J) :
    p ∈ (build b a).1.tree ↔
      ∃ r ∈ a.roster, (page b a (run a.root a.arcs a.fuel).1 r).1.1 = p := by
  simp only [build,List.map_map,List.mem_map,Function.comp_apply]

theorem point_mem (p : Corner J) :
    p ∈ (build b a).1.localPos ↔
      ∃ r ∈ a.roster, ∃ x ∈ b.corners r.2,
        (corner b a r.2 r.1 (guide a.root (a.seed,a.seed) (run a.root a.arcs a.fuel).1 r.1).2.2.1 x).1
          = p := by
  simp only [build,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨r,h,rfl⟩,g⟩
    refine ⟨r,h,?_⟩
    simpa only [page,List.map_map,List.mem_map,Function.comp_apply] using g
  · rintro ⟨r,h,g⟩
    refine ⟨_,⟨r,h,rfl⟩,?_⟩
    simpa only [page,List.map_map,List.mem_map,Function.comp_apply] using g

end VertexDecision.Trace.Build.Atlas
