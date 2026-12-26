import VertexDecision.ShortDegree
import VertexDecision.SimpleTiles
import VertexDecision.RingMesh

noncomputable section
namespace VertexDecision.Cap
open Flare Plane

namespace Blocks.Cycles
open Short

variable {Z F V W : Type} {D : Blocks Z F V W} (C : D.Cycles) {Y : V → V2}
variable (h : D.Positive Y) (f : F)

def pos (D : Blocks Z F V W) (Y : V → V2) (f : F) (i : ℕ) := Y (D.start (D.atRank f i))

local notation "u" => pos D Y f

include h C in
theorem consecutive {i j : ℕ} (a : i+1<C.size f) (b : j<C.size f)
    (e : j ≠ i) (g : j ≠ i+1) : 0 < Cell.turn (u i) (u (i+1)) (u j) := by
  unfold pos
  rw [atRank_succ]
  apply h _ _ (by simp)
  · intro v
    have p := congrArg C.rank v
    rw [C.index b,C.index (f:=f) (i:=i) (by omega)] at p
    exact e p
  · intro v
    rw [← atRank_succ] at v
    have p := congrArg C.rank v
    rw [C.index b,C.index a] at p
    exact g p

include h C in
theorem ascending {i j k : ℕ} (a : i<j) (b : j<k) (c : k<C.size f) :
    0 < Cell.turn (u i) (u j) (u k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have d := C.consecutive h f c (j:=i) (by omega) (by omega) (by omega)
    rw [← Cell.rotate] at d
    by_cases e : j=k
    · subst j
      exact d
    have t := ih (by omega) (by omega)
    by_contra! m
    have ne : D.atRank f i ≠ D.atRank f j := by
      intro v
      have p := congrArg C.rank v
      rw [C.index (f:=f) (i:=i) (by omega),C.index (f:=f) (i:=j) (by omega)] at p
      omega
    rw [Slice.reverse] at m
    exact h.avoided (x:=D.atRank f i) (a:=D.atRank f j) (b:=D.atRank f k) (c:=D.atRank f (k+1))
      (by simp) (by simp) (by simp) ne d (neg_nonpos.mp m) t.le

def pt (s : Side D.Chip) := D.start (C.vertex s)
def face (t : D.Chip) := Set.range (fun i => C.pt (i,t))
theorem below (t : D.Chip) : C.face t ⊆ D.sheet (D.block t.val) := by
  rintro _ ⟨i,rfl⟩
  exact ⟨_,C.region (i,t),rfl⟩

include h in
theorem positive (s : Side D.Chip) :
    0 < Cell.turn (Y (C.pt s)) (Y (C.pt (turn s))) (Y (C.pt (prev s))) := by
  rcases s with ⟨i,t⟩
  have a := increasing (C.good t)
  have g := C.ascending h (D.block t.val) a.1 a.2.1 a.2.2
  rcases three i with rfl|rfl|rfl
  · exact g
  · rw [← Cell.rotate]
    exact g
  · rw [Cell.rotate]
    exact g

include h C in
theorem diagonal {a b i : ℕ} (bs : b<C.size f) (l : a ≤ i) (r : i ≤ b) :
    Cell.turn (u a) (u b) (u i) ≤ 0 ∧ (Cell.turn (u a) (u b) (u i)=0 → i=a ∨ i=b) := by
  rcases l.eq_or_lt with e|e
  · subst i
    exact ⟨(Slice.start _ _).le,fun _ => .inl rfl⟩
  rcases r.eq_or_lt with g|g
  · subst i
    exact ⟨(Slice.finish _ _).le,fun _ => .inr rfl⟩
  rw [Slice.reverse]
  have t := neg_lt_zero.mpr (C.ascending h f e g bs)
  exact ⟨t.le,fun p => (t.ne p).elim⟩

include h in
theorem later (t w : D.Chip) (e : D.block t.val = D.block w.val) (l : C.num t<C.num w) :
    Slice.Meet Y (C.face t) (C.face w) := by
  let n := C.area t
  let f := D.block t.val
  let k := C.num t
  let a := x n (k+1) 0
  let b := x n (k+1) 2
  let functor := Cell.turn (pos D Y f a) (pos D Y f b)
  have m : C.area w = n := congrArg C.size e.symm
  have g : C.num w + 2<n := m ▸ C.good w
  have r : k<C.num w := l
  have geom := increasing (n:=n) (k:=k+1) (by omega)
  have ab : a<b := geom.1.trans geom.2.1
  have bs : b<C.size f := geom.2.2
  have ends : D.start (D.atRank f a) ∈ C.face t ∧ D.start (D.atRank f b) ∈ C.face t := by
    by_cases p : k%2=0
    · exact ⟨⟨1,congrArg (fun i => D.start (D.atRank f i))
               (show x n k 1 = a by simp only [a,x,p,ite_true]; omega)⟩,
             ⟨2,congrArg (fun i => D.start (D.atRank f i))
               (show x n k 2 = b by simp only [b,x]; omega)⟩⟩
    · exact ⟨⟨0,congrArg (fun i => D.start (D.atRank f i))
               (show x n k 0 = a by simp only [a,x]; omega)⟩,
             ⟨1,congrArg (fun i => D.start (D.atRank f i))
               (show x n k 1 = b by simp only [b,x,ite_eq_right p]; omega)⟩⟩
  have left (z : V) (hz : z ∈ C.face t) : 0 ≤ functor (Y z) := by
    obtain ⟨i,rfl⟩ := hz
    have p : x n k i ≤ a ∨ b ≤ x n k i := by
      rcases three i with rfl|rfl|rfl <;> simp only [a,b,x] <;> (try split_ifs) <;> omega
    change 0 ≤ Cell.turn (pos D Y f a) (pos D Y f b) (pos D Y f (x n k i))
    rcases p with p|p
    · rcases p.eq_or_lt with q|q
      · rw [q,Slice.start]
      · rw [← Cell.rotate]
        exact (C.ascending h f q ab bs).le
    · rcases p.eq_or_lt with q|q
      · rw [← q,Slice.finish]
      · exact (C.ascending h f ab q (bound (C.good t) i)).le
  have right (z : V) (hz : z ∈ C.face w) : functor (Y z) ≤ 0 ∧ (functor (Y z)=0 → z ∈ C.face t) := by
    obtain ⟨i,rfl⟩ := hz
    have d := increasing g
    have ar : a ≤ x n (C.num w) i ∧ x n (C.num w) i ≤ b := by
      have l' : a ≤ x n (C.num w) 0 := by simp only [a,x]; omega
      have r' : x n (C.num w) 2 ≤ b := by simp only [b,x]; omega
      rcases three i with rfl|rfl|rfl <;> omega
    have v := C.diagonal h f bs ar.1 ar.2
    change functor (pos D Y (D.block w.val) (x (C.area w) (C.num w) i)) ≤ 0 ∧
      (functor (pos D Y (D.block w.val) (x (C.area w) (C.num w) i)) = 0 →
        D.start (D.atRank (D.block w.val) (x (C.area w) (C.num w) i)) ∈ C.face t)
    rw [m,← e]
    exact ⟨v.1,fun q => (v.2 q).elim (fun r => r.symm ▸ ends.1) (fun r => r.symm ▸ ends.2)⟩
  intro p ht hw
  have flat : Slice.Flat functor := Slice.through _ _
  have nonneg : 0 ≤ functor p := by
    apply (Slice.high _ flat _ Set.univ _ ht).1
    rintro _ ⟨z,j,rfl⟩
    exact ⟨left z j,fun _ => Set.mem_univ _⟩
  have v : 0 ≤ -functor p ∧ (-functor p = 0 → p ∈ convexHull ℝ (Y '' (C.face t ∩ C.face w))) := by
    apply Slice.high _ (Slice.neg flat) _ _ _ hw
    rintro _ ⟨z,j,rfl⟩
    exact ⟨neg_nonneg.mpr (right z j).1,fun a => ⟨z,⟨(right z j).2 (neg_eq_zero.mp a),j⟩,rfl⟩⟩
  exact v.2 (le_antisymm (neg_nonpos.mpr nonneg) v.1)

theorem triangles (g : D.CleanPlan Y) (s t : D.Chip) : Slice.Meet Y (C.face s) (C.face t) := by
  by_cases e : D.block s.val = D.block t.val
  · rcases lt_trichotomy (C.num s) (C.num t) with h|h|h
    · exact C.later g.1 s t e h
    · have q := C.chip_unique e h
      subst t
      exact fun _ a _ => by rwa [Set.inter_self]
    · intro p a b
      rw [Set.inter_comm]
      exact C.later g.1 t s e.symm h p b a
  obtain ⟨a,b⟩ := (g.2 _ _ e).elim (fun k => k.cut g.1) (fun k => k.cut)
  exact a.restrict b (g.1.injective _) (C.below s) (C.below t)

include h in
theorem tangent {s : Side D.Chip} {z : Z} (b : D.block z = D.block s.2.val)
    (a : C.vertex s=z ∨ C.vertex s=D.next z)
    (d : C.vertex (turn s)=z ∨ C.vertex (turn s)=D.next z) :
    C.vertex s=z := by
  rcases a with g|g
  · exact g
  have t := C.positive h s
  unfold pt at t
  rcases d with e|e
  · rw [g,e,Cell.rotate,Slice.reverse] at t
    exact (not_lt.mpr (h.weak (b.trans (C.region (prev s)).symm)).1 (neg_pos.mp t)).elim
  · rw [g,e] at t
    simp [Cell.turn,det] at t

theorem direct (g : D.CleanPlan Y) (s j : Side D.Chip)
    (a : C.pt s = C.pt j) (b : C.pt (turn s) = C.pt (turn j)) : s=j := by
  by_cases eq : D.block s.2.val = D.block j.2.val
  · exact C.edge_inj (D.distinct _ _ ((C.region s).trans (eq.trans (C.region j).symm)) a)
      (D.distinct _ _ ((C.region (turn s)).trans (eq.trans (C.region (turn j)).symm)) b)
  rcases g.2 _ _ eq with ⟨z,w,l,r,x,y⟩|⟨n,c,h,k⟩
  · have seam (d₁ v : Side D.Chip) (i : d₁.2=s.2) (t : v.2=j.2) (e : C.pt d₁=C.pt v) :
        (C.vertex d₁=z ∨ C.vertex d₁=D.next z) ∧ (C.vertex v=w ∨ C.vertex v=D.next w) := by
      have left := g.1.weak (a:=z) (b:=C.vertex d₁) (by rw [C.region,i,l])
      have right := g.1.weak (a:=w) (b:=C.vertex v) (by rw [C.region,t,r])
      have rev : Cell.turn (D.Located Y z) (D.Located Y (D.next z)) (D.Located Y (C.vertex d₁)) =
          -Cell.turn (D.Located Y w) (D.Located Y (D.next w)) (D.Located Y (C.vertex v)) := by
        unfold Located
        unfold pt at e
        rw [← x,← y,e]
        simp [Cell.turn,det]
        ring
      exact ⟨left.2 (by linarith [left.1,right.1]),right.2 (by linarith [left.1,right.1])⟩
    have one := seam s j rfl rfl a
    have two := seam (turn s) (turn j) rfl rfl b
    unfold pt at a
    rw [C.tangent g.1 l one.1 two.1,C.tangent g.1 r one.2 two.2] at a
    exact (D.no_loop z (D.distinct _ _ (D.same z) (y.symm.trans a.symm))).elim
  · have left := h _ (C.region s)
    have right := k _ (C.region j)
    unfold pt at a
    unfold Located at left right
    rw [a] at left
    exact (lt_asymm left right).elim

end Blocks.Cycles

namespace Pins
variable {U K R : Type} [Fintype R] {A : Pins U K R} {Y : Plates.Belt R → V2}

theorem strip_oriented (h : A.grid.Positive Y) : A.strip.Oriented Y :=
  fun s => (A.plates.blocksCyclic A.visible).positive h s

theorem strip_mesh (h : A.grid.CleanPlan Y) : A.strip.LowMesh Y := by
  intro s t
  rw [A.strip.block_range,A.strip.block_range]
  exact (A.plates.blocksCyclic A.visible).triangles h s.2 t.2

theorem strip_simple (h : A.grid.CleanPlan Y) : A.strip.Simple := by
  apply A.strip.direct_simple ((A.plates.blocksCyclic A.visible).direct h)
  intro w e
  have m := congrArg A.plates.mark e
  rw [A.strip_order,A.strip_order,A.plates.marked,A.plates.marked] at m
  suffices ∀ x, A.plates.march (A.plates.march x) ≠ x from this _ m
  rintro ⟨x,i⟩
  rcases Plates.phases i with rfl|rfl|rfl|rfl <;> intro q
  · exact (by decide : (2 : Fin 4) ≠ 0) (congrArg Prod.snd q)
  · exact (by decide : (3 : Fin 4) ≠ 1) (congrArg Prod.snd q)
  · exact (by decide : (0 : Fin 4) ≠ 2) (congrArg Prod.snd q)
  · exact (by decide : (1 : Fin 4) ≠ 3) (congrArg Prod.snd q)

end Pins
end VertexDecision.Cap
