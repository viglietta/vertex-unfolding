import VertexMachine.SourceCompile
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.RealSystem
namespace VertexMachine.Source
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}

open Restrict (Var)
variable {G : (x : A) → List (Gate (X x))}

theorem compileT (p : Rows w l c) (h : Rows w G (fun x => gateCode (c x))) (s : Len w n) :
    Equations w (addr c (fun x => (G x).length) n)
      (fun x => Restrict.compileWith (l x) (G x) (n x)) := by
  unfold Restrict.compileWith
  apply append
  · apply append
    · apply append initT
      simp only [Rows,List.map_map]
      apply Rows.transform p
      intro B u j i e f
      exact addT (srcT (u0:=i) f) (altT (u0:=i) f) (constT _)
    · apply bind (enum s)
      intro B u j i e f
      exact startT (j:=i) f
  · apply bind (enum (Rows.size h))
    intro B u j i e f
    exact emitT (j:=i) f (s.via j e) (g:=fun x => (G (j x)).get (i x))
      (Rows.pick (Rows.via h j e) i f)

theorem translateT [∀ x, Fintype (X x)] [e : ∀ x, Enumeration (X x)]
    (p : Rows w (fun x => (e x).names) c)
    (inj : ∀ x, Function.Injective (c x))
    (h : Rows w G (fun x => gateCode (c x))) :
    EquationTime w (fun x => (Reduction.translate (G x)).equations) := by
  have a : Len w fun x => Fintype.card (X x) := changeNat (Rows.size p) (fun x => (e x).length)
  have k := Rows.size h
  have t : Len w fun x => budget (Fintype.card (X x)) (G x).length :=
    ((a.times 3).add k).add (Len.const 7)
  let _ : ∀ x, DecidableEq (X x) := fun x => (e x).eq
  let _ : ∀ x, DecidableEq (Var (X x) (G x).length (budget (Fintype.card (X x)) (G x).length)) :=
    fun x => by
      let _ : DecidableEq (X x) := (e x).eq
      unfold Var
      infer_instance
  exact number (alphabet p k t) (fun x => address_inj (inj x))
    (fun x => Restrict.names_cover (e x).full _ _) (compileT p h t)

end
end VertexMachine.Source
