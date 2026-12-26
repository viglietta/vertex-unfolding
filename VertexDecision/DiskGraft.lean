import VertexDecision.DiskBranch

noncomputable section
namespace VertexDecision.DiskStrict
open Flare DiskSection Branches

variable {D : Type} {b : Batch D} {M : ℝ} {d : D} {o : Index} {z : V2}
    {s : Walk b M d o z} {x : V2}

structure Child (M : ℝ) (p : V2) where
  q : V2
  a : V2
  c : V2
  filler : Set V2
  rest : Set V2
  t : ℝ
  positive : 0 < t
  join : Bridge filler p q M
  left : Foot q a M t
  right : Foot q c M t
  short : ∀ x ∈ filler, x.2 < q.2+3*t/8
  later : ∀ x ∈ rest, q.2+3*t/8 ≤ x.2

def Child.whole (k : Child M x) := k.filler ∪ (Tri k.q k.a k.c ∪ k.rest)

variable {x : Index → V2} {i j : Index} {k : Child M (x i)}
    {B : ℝ} {N : ℕ}

structure Graft (s : Walk b M d o z) (x : Index → V2) (i : Index)
    (k : Child M (x i)) : Prop where
  free : i ≠ o
  single : DiskMap.orig i = DiskMap.orig (next i)
  space : k.whole ⊆ square (b.t d) (x i)

theorem Walk.Clearance.contacts (h : s.Clearance x) (g : Graft s x i k) (mp : 0 < M) :
    let P := s.closed (DiskMap.side i)
    P ∩ k.filler = {x i} ∧ k.filler ∩ Tri k.q k.a k.c = {k.q} ∧
    Disjoint k.filler k.rest ∧ Disjoint P (Tri k.q k.a k.c ∪ k.rest) ∧
    (∀ f, f ≠ DiskMap.side i → Disjoint k.whole (s.closed f)) ∧
    (∀ y ∈ k.whole, y.2 < z.2) := by
  have high : ∀ y ∈ s.closed (DiskMap.side i), Exposed (0,1) (x i) y := by
    simpa [Exposed,dot2] using h.highest i g.single
  obtain ⟨a,c,e,f⟩ := k.join.attach mp k.positive (h.corner i)
    high k.left k.right k.short k.later
  exact ⟨a,c,e,f,fun l ne => (h.clear i l ne).mono_left g.space,
    fun y p => h.low i g.free y (g.space p)⟩

theorem Walk.Clearance.separated (h : s.Clearance x) {v : Child M (x j)}
    (e : Graft s x i k) (g : Graft s x j v) (diff : i ≠ j) :
    Disjoint k.whole v.whole := (h.apart i j diff).mono e.space g.space

open Cap Cap.Links
theorem graft_from_heights {E F : Type} [Fintype E] [Fintype F] [Fintype D]
    {face : F → V3 → Prop} (m : Dock D E)
    (desc : m.Descending M B N b.t) (mp : 10000 ≤ M) (base : 1 ≤ B)
    {u v : End E} (out : m.away u) (step : m.G.exit u v)
    (parent : d = m.G.port u) (child : k.t = b.t (m.G.port (opp v)))
    (size : BranchSize k.whole (x i) B M k.t N face)
    (free : i ≠ o) (one : DiskMap.orig i = DiskMap.orig (next i)) :
    Graft s x i k := by
  have fit := desc.pocket m mp base out step
  rw [← parent,← child] at fit
  have lp : 0 < b.t d := by
    have p : 0 < 4*M*B := by
      have : 0 < M := by linarith
      have : 0 < B := by linarith
      positivity
    exact p.trans_le (desc.large _)
  exact ⟨free,one,size.inside (by linarith) lp k.positive fit⟩

end VertexDecision.DiskStrict
