import VertexMachine.Floor
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Param
variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ} {p q : A → ℚ}
open Dyadic

open Jet SmallRoot

theorem sharpT (h : Len w n) (k : ℕ) (z : Len w m) : Len w fun i => sharp (n i) k (m i) :=
  (((len_budget h k).add (len_budget h k)).add z).add (Len.const 4)

theorem taxT (h : Len w n) (k : ℕ) (z : Len w m) : Len w fun i => tax (n i) k (m i) := by
  have a := Len.const (w:=w) 1
  exact ((((((len_budget h k).add a).add z).add a).add z).add a).add a

theorem feeT (h : Len w n) (k : ℕ) (z : Len w m) : Len w fun i => fee (n i) k (m i) := by
  have a := Len.const (w:=w) 1
  have e := z.add a
  have t := taxT h (inc k) e
  have f := (h.add a).add (sharpT h (testA k) (taxT h (inc (inc k)) (e.add a)))
  have g := (f.add (sharpT h (testB k) t)).add (sharpT h (testC k) (t.add a))
  have j := len_budget h 1
  exact (g.add (sharpT h (testD k) ((j.add t).add a))).add (sharpT h (testE k) ((j.add e).add a))

theorem bitsT (a : Len w n) : Len w fun i => bits (n i) := by
  have h := ((Len.const 2).mul a).add (Len.const 1)
  exact feeT h tipIndex ((Len.const 8).mul (h.add (Len.const 1)))

def Eval (w : A → Word) (e : A → Expr) : Prop :=
  ∃ k, (∀ i, (e i).rank = k) ∧ ∀ {n m : A → ℕ}, Len w n → Len w m →
    Qval w fun x => (e x).run (n x) (m x)

variable {e f : A → Expr}

theorem Eval.atom (a : Qval w p) : Eval w fun i => Expr.atom (p i) :=
  ⟨1,fun _ => rfl,fun _ _ => a⟩

theorem Eval.neg (a : Eval w e) : Eval w fun i => (e i).neg := by
  obtain ⟨k,u,b⟩ := a
  exact ⟨k,u,fun h t => negQ (b h t)⟩

theorem Eval.add (a : Eval w e) (b : Eval w f) : Eval w fun i => (e i).add (f i) := by
  obtain ⟨k,u,r⟩ := a
  obtain ⟨l,v,s⟩ := b
  refine ⟨addCost k l,fun i => by simp only [Expr.rank,u,v],?_⟩
  intro n m h t
  have j := t.add (Len.const 1)
  exact addQ (r h j) (s h j)

theorem Eval.mul (a : Eval w e) (b : Eval w f) : Eval w fun i => (e i).mul (f i) := by
  obtain ⟨k,u,r⟩ := a
  obtain ⟨l,v,s⟩ := b
  refine ⟨prodCost k l,fun i => by simp only [Expr.rank,u,v],?_⟩
  intro n m h t
  have j := ((t.add (len_budget h k)).add (len_budget h l)).add (Len.const 2)
  exact (mulQ (r h j) (s h j)).change fun i => by simp only [Expr.run,u,v]

theorem Eval.sqrt (a : Eval w e) : Eval w fun i => (e i).sqrt := by
  obtain ⟨k,u,r⟩ := a
  refine ⟨sqrtCost k,fun i => by simp only [Expr.rank,u],?_⟩
  intro n m h t
  have j := t.add (Len.const 1)
  exact rootT j (r h (j.mul (Len.const 2)))

theorem Eval.inv (a : Eval w e) : Eval w fun i => (e i).inv := by
  obtain ⟨k,u,r⟩ := a
  refine ⟨k,u,?_⟩
  intro n m h t
  have j := len_budget h k
  exact (recInvT j (r h (((t.add j).add j).add (Len.const 2)))).change fun i =>
    by simp only [Expr.run,u]

end Param
end
end VertexMachine
