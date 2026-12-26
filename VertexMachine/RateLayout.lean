import VertexMachine.RateSearch

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open VertexDecision VertexDecision.Dyadic Cap Cap.Plates
namespace VertexMachine.Param
open Board (prod Small)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {u : B → Word}
    {n m r : A → ℕ} {p q : A → ℚ} {v : A → Input} {f : ∀ x, Fin (m x) → Input}

theorem rateWeight (a : Len w n) (b : Len w r) : Len w (fun x => Dyadic.weight (n x) (r x)) :=
  ((((((bitsT a).times 3).times 2).add (b.times 4)).add (Len.const 3)).add (Len.const 1)).times 41

variable {R : A → Type} {e : ∀ x, R x → Word} {g : ∀ x, Layout (R x) (m x)}

theorem layoutRowT (h : Qval w p)
    (low : Maps w (fun x => Print.belt (e x)) (fun _ => xy)
      (fun x => (g x).low (n x) (p x)))
    (sites : ∀ {B : Type} {v : B → Word} (j : B → A), Fast v (fun i => w (j i)) →
      Sites v (fun i => e (j i)) (fun i => g (j i)))
    (step : Maps w (fun x => Print.belt (e x)) (fun x => Print.belt (e x))
      (fun x => (g x).advance))
    (back : Maps w (fun _ => key) (fun x => Print.belt (e x)) (fun x => (g x).index.symm)) :
    Maps w (fun _ => key) (fun _ => rateInput) (fun x => (g x).row (n x) (p x)) := by
  constructor
  intro B v j i hw hi
  let u (x : B) := (g (j x)).index.symm (i x)
  have d := sites j hw
  have hu : Fast v (fun x => Print.belt (e (j x)) (u x)) := back.call j i hw hi
  have first : Fast v (fun x => e (j x) (u x).1) := left hu
  have test : Bit v (fun x => decide ((u x).2 = 0)) :=
    sameT (e:=fun _ => @key 4) (r:=fun x => (u x).2) (y:=fun _ => 0)
      (fun _ => Source.key_inj) (right hu) (Fast.const _)
  have kernel : Fast v (fun x => e (j x)
      (if (u x).2=0 then (u x).1 else (g (j x)).along (u x).1)) := by
    refine (test.branch first (d.next first)).change fun x => ?_
    simp only [decide_eq_true_eq]
    split <;> rfl
  have a := xyT (low.call j u hw hu)
  have b := xyT (low.call j _ hw (step.call j u hw hu))
  have c := d.site kernel
  have z := d.z kernel
  have dx := subQ b.x a.x
  have dy := subQ b.y a.y
  have r := divQ (subQ (mulQ dx (subQ c.y a.y)) (mulQ dy (subQ c.x a.x)))
    (mulQ (addQ (mulQ dx dx) (mulQ dy dy)) (subQ (h.via j hw) z))
  exact dx.pair (dy.pair (mulQ r (negQ dy)))

theorem speedsT (a : Len w n) (b : Len w m) (d : Len w r) (h : Qval w p) (eps : Qval w q)
    (low : Maps w (fun x => Print.belt (e x)) (fun _ => xy)
      (fun x => (g x).low (n x) (p x)))
    (sites : ∀ {B : Type} {v : B → Word} (j : B → A), Fast v (fun i => w (j i)) →
      Sites v (fun i => e (j i)) (fun i => g (j i)))
    (step : Maps w (fun x => Print.belt (e x)) (fun x => Print.belt (e x))
      (fun x => (g x).advance))
    (index : Maps w (fun x => Print.belt (e x)) (fun _ => key) (fun x => (g x).index))
    (back : Maps w (fun _ => key) (fun x => Print.belt (e x)) (fun x => (g x).index.symm)) :
    Maps w (fun x => Print.belt (e x)) (fun _ => ratWord)
      (fun x => (g x).speeds (n x) (r x) (p x) (q x)) := by
  have rates := rateT (rateWeight a d) b eps (layoutRowT h low sites step back)
  exact ⟨fun j i hw hi => rates.call j _ hw (index.call j i hw hi)⟩

end
end VertexMachine.Param
