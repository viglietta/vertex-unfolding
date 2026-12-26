import VertexDecision.UniversalSealSpread
import VertexDecision.UniversalAwningScale

noncomputable section
namespace VertexDecision.Universal.Imprint
open Flare Tilt Branches Ten Ten.World UniversalWrite
open Decor (Seating Rims Weld Sound main)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ} {α : ℕ → Turn}

open Cap Filter _root_.Topology
variable {g : F → V2 → V2} {s : Seating r a L} {σ : F → Stage}

def core (r : Rims flip) (g : F → V2 → V2) (i : F) :=
  g i '' Lock.Plate.corners (r.rim i)

def extras (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (g : F → V2 → V2)
    (w : Weld D) (j : Bool) (i : ℕ) :=
  g (main flip w false) '' (localMap s w '' Opening.copy d L α false j i)

def carry (flip : Weld D → Bool) (σ : F → Stage) (d : ℕ) :
    Decor.Face D d → Stage :=
  Sum.elim σ (fun z => σ (main flip z.1 false))

def baseAt (r : Rims flip) (g : F → V2 → V2) (i : F) (x : XY) :=
  g i (r.old i x)

def clears (A B : Set V2) (p q : Stage) :=
  ∀ᶠ t : ℝ in 𝓝[>] 0, Disjoint (convexHull ℝ (p.pose t '' A)) (convexHull ℝ (q.pose t '' B))

theorem clears.swap {A B : Set V2} {p q : Stage} (c : clears A B p q) :
    clears B A q p := c.mono fun _ e => e.symm

theorem unchanged {A B : Set V2} {p q : Stage} (f : A.Finite) (k : B.Finite)
    (e : Disjoint (convexHull ℝ A) (convexHull ℝ B)) : clears A B p q := by
  have t : (A ∪ B).Finite := f.union k
  let _ := t.fintype
  have eq (s : Stage) (z : ℝ) (S : Set V2) (h : S ⊆ A ∪ B) :
      (fun x : ↥(A ∪ B) => s.pose z x.val) '' {x | x.val ∈ S} = s.pose z '' S := by
    ext y
    constructor
    · rintro ⟨x,u,rfl⟩
      exact ⟨x.val,u,rfl⟩
    rintro ⟨x,u,rfl⟩
    exact ⟨⟨x,h u⟩,u,rfl⟩
  have l z := eq p z A Set.subset_union_left
  have r z := eq q z B Set.subset_union_right
  have ok := StrictTree.disjoint_motion (a:=fun x : ↥(A ∪ B) => x.val ∈ A)
    (b:=fun x => x.val ∈ B) (g:=fun z x => p.pose z x.val)
    (h:=fun z x => q.pose z x.val) (fun _ => p.cont _) (fun _ => q.cont _)
    (by rw [l,r,show p.pose 0 = id from funext (p.start),
       show q.pose 0 = id from funext (q.start),Set.image_id,Set.image_id]; exact e)
  filter_upwards [ok] with z h
  rw [l,r] at h
  exact h

structure Base (r : Rims flip) (g : F → V2 → V2) (σ : F → Stage) : Prop where
  rigid : Rigid g
  direct : Direct g
  pin : Pinned r g
  joined : ∀ p ∈ D.pins, convexHull ℝ (core r g p.src) ∩ convexHull ℝ (core r g p.dst) =
    {baseAt r g p.src p.left}
  joint : ∀ p ∈ D.pins, Stage.Joint (σ p.dst) (σ p.src) (baseAt r g p.dst p.right)
  clear : ∀ i k, i ≠ k → ¬D.adj i k → clears (core r g i) (core r g k) (σ i) (σ k)

structure Fringe (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (g : F → V2 → V2) : Prop where
  fixed : ∀ w j, extras s d α g w j (d+3) = core r g (main flip w false)
  apart : ∀ w j i, i ≤ d+2 → ∀ k, main flip w false ≠ k →
    Disjoint (convexHull ℝ (extras s d α g w j i)) (convexHull ℝ (core r g k))
  cross : ∀ w v, w ≠ v → ∀ j b i k, i ≤ d+2 → k ≤ d+2 →
    Disjoint (convexHull ℝ (extras s d α g w j i)) (convexHull ℝ (extras s d α g v b k))

end VertexDecision.Universal.Imprint
