import VertexDecision.UniversalRegularPair

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q} {x : XY}
set_option synthInstance.maxSize 16384

theorem prior (v : Distance.Block Q) {x : XY}
    (w : (cell h v,x) ∈ Exclusive.slots (route u h Q).board.pins) :
    ∃ q, step (Block.cell v) q ∧ x = Trunk.post u (Block.cell v) q := by
  obtain ⟨p,g,k⟩ := Exclusive.slot_iff.mp w
  have z : ∃ k, paired (cell h v) k x := by
    rcases List.mem_append.mp g with z|z
    · rcases List.mem_append.mp z with f|r
      · obtain ⟨⟨i,j,l,r⟩,lp,rfl⟩ := List.mem_map.mp f
        obtain rfl : l = r := Outlet.same _ lp
        simp only [Pin.map] at k
        rcases k with k|k
        · obtain ⟨b,g⟩ := Prod.mk.inj k
          exact ⟨.inl j,.inl (by rw [b,g]; exact (route u h Q).old.pins _ lp)⟩
        obtain ⟨b,g⟩ := Prod.mk.inj k
        exact ⟨.inl i,.inr (by rw [b,g]; exact (route u h Q).old.pins _ lp)⟩
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
      rcases k with k|k <;> cases (Prod.mk.inj k).1
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp z
    rcases k with k|k
    · exact (apart v (.inr (.inr l) : Rail u h Q) (Sum.inl.inj (Prod.mk.inj k).1)).elim
    cases (Prod.mk.inj k).1
  obtain ⟨_,k⟩ := z
  obtain ⟨e,f,p,_,z⟩ := pair k
  exact ⟨other e f,by rw [p]; exact adjacent _ _,z.trans (lines _ _ _ p)⟩

theorem controls (v : Distance.Block Q) :
    (route u h Q).board.corners (cell h v) ⊆ Trunk.tile u (Block.cell v) (Block.dirs u h v) := by
  intro y hy
  rw [← Block.stock]
  exact Wire.keep _ _ hy

def Few (b : Mask) :=
  (b 0).isSome.toNat + (b 1).isSome.toNat + (b 2).isSome.toNat + (b 3).isSome.toNat ≤ 2

def install (h : 0 < u) (v : Distance.Block Q) (b : Mask) (n : Few b)
    {L : ℝ} (big : 40000 ≤ L) : Fabric.Outline (route u h Q).board u (cell h v) where
  rim := rim (1/(10*L)) b
  origin := offset (Block.cell v)
  rich := shifted (small big)
  zero := zero
  bound := by
    rw [rim,List.length_map,stock,sides]
    unfold Few at n
    omega
  core := fun _ g => core h (controls _ g)
  prior x hx := by
    obtain ⟨q,g,rfl⟩ := prior v hx
    exact pin_at h g

end VertexDecision.Universal.Regular
