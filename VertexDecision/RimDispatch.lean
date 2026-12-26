import VertexDecision.RimSeats
import VertexDecision.HeightRoot

noncomputable section

namespace VertexDecision.DiskSection
open Flare Cap Cap.Links DiskMap
open scoped Classical

variable {D E U : Type} {G : Links D E} {r : Seats G}
variable {s : E} {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3}

namespace Kit

theorem reordered (k : Kit M q t K walls rim rank b r s) (order : End E → ℕ) :
    Kit M q t K walls rim rank b (r.reversePlan order) s :=
  ⟨k.tree,k.valid,k.charts,k.field,k.same,k.lateral,k.supports⟩

theorem reorder_schedule [Fintype D] (k : Kit M q t K walls rim rank b r s)
    (order : End E → ℕ) (n : ℕ) (W : D → V3) :
    (k.reordered order).stock.Schedule n W ↔ k.stock.Schedule n W := by
  constructor <;> intro p <;> exact ⟨p.origin,p.left,p.right,p.side,p.wall,p.allowed,p.tall,p.tip⟩

end Kit

namespace Seats

def Nested (r : Seats G) (order : End E → ℕ) : Prop :=
  ∀ u v, r.Same u v → order u < order v → r.num v < r.num u

theorem reverse_nested (r : Seats G) (order : End E → ℕ) :
    (r.reversePlan order).Nested order := fun _ _ e h => r.reverse_num order e h

theorem Nested.picks {order : End E → ℕ} (h : r.Nested order) (b : Batch D)
    {u v : End E} (same : r.Same u v) (lt : order u < order v) :
    r.pick b v < r.pick b u := by
  unfold pick
  rw [same.1,same.2,reserve_lt]
  exact h u v same lt

def exterior (s : E) (u : End E) : Shell.Core U E :=
  if u = (s,false) then Shell.firstWall else Shell.filler u.1

theorem exterior_unique (tree : G.Tree) (s : E) {u v : End E}
    (p : G.port u = G.port v) (e : exterior (U := U) s u = exterior s v) : u = v := by
  by_cases a : u = (s,false) <;> by_cases c : v = (s,false)
  · exact a.trans c.symm
  · simp [exterior,a,c,Shell.firstWall,Shell.filler] at e
  · simp [exterior,a,c,Shell.firstWall,Shell.filler] at e
  apply sameEnd tree _ p
  exact Shell.filler_inj (by simpa [exterior,a,c] using e :
    Shell.filler (U := U) u.1 = Shell.filler v.1)

theorem exterior_on (support : r.supports walls rim s M)
    (first : walls Shell.firstWall (r.point rim (s,false)))
    (last : walls (Shell.filler s) (r.point rim (s,true))) (u : End E) :
    walls (exterior s u) (r.point rim u) := by
  rcases u with ⟨e,i⟩
  by_cases eq : e = s
  · subst e
    cases i
    · simpa [exterior] using first
    · simpa [exterior] using last
  simpa [exterior,eq] using (r.supported support (e,i) eq).first

theorem panel_on (valid : b.Valid M q walls rim rank) (r : Seats G) (u : End E) :
    b.faces walls (.inr (G.port u,side (r.pick b u))) (r.point rim u) := by
  change b.side (G.port u) (r.pick b u) (r.point rim u)
  rw [← Batch.seat valid r u]
  exact .inl rfl

end Seats
end VertexDecision.DiskSection

namespace VertexDecision.Cap.Outline
open Flare DiskSection Links
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)
variable (slotEnd : Bool → P → Fin 3) (which : Ordinary P sel → Row → Bool → Bool)
variable (G : Links T (Nonroot r))

local notation "Req" => End (SurfaceE P sel)
local notation "Graph" => L.structureGraph special G sel order
local notation "addr" => L.assigned special slotEnd sel order which

theorem allocate_nested (hit : L.Hits G sel) (rank : Req → ℕ) :
    ∃ seats : Seats Graph, seats.Nested rank ∧
      (∀ u : Req, (seats.atRim u,(Graph).port u) = addr u.1 u.2) ∧
      (∀ pos : CoreV V P B sel → V3,
        seats.point (rimPos sel pos) = L.pin special sel order pos slotEnd which) ∧
      ∀ b : Batch (UnitDisk P sel), ∀ u : Req,
        L.allUses special sel order b.sort
          (.inr ((Graph).port u,DiskMap.side (seats.pick b u))) (.inl (.inr (addr u.1 u.2))) := by
  obtain ⟨num,inj,ends⟩ := L.seat_plan special slotEnd sel order which G hit
  have eq (u : Req) : (addr u.1 u.2).2 = (Graph).port u := by
    rcases u with ⟨e,_|_⟩
    · exact (ends e).1
    · exact (ends e).2
  let a : Seats Graph := {
    atRim := fun u => (addr u.1 u.2).1
    num := num
    unique := by
      intro u v h
      obtain ⟨p,r⟩ := Prod.mk.inj h
      obtain ⟨l,n⟩ := Prod.mk.inj r
      exact inj (Prod.ext (Prod.ext l ((eq u).trans (p.trans (eq v).symm))) n)
  }
  let seats := a.reversePlan rank
  have loc (u : Req) : (seats.atRim u,(Graph).port u) = addr u.1 u.2 := Prod.ext rfl (eq u).symm
  refine ⟨seats,a.reverse_nested rank,loc,?_,?_⟩
  · intro pos
    funext u
    change rimPos sel pos ((Graph).port u) (seats.atRim u) =
      rimPos sel pos (addr u.1 u.2).2 (addr u.1 u.2).1
    rw [← loc]
  · intro b u
    rw [← loc]
    exact L.panel_contact special sel order b.sort (seats.atRim u,(Graph).port u) (seats.num u)

end VertexDecision.Cap.Outline
