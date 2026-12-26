import VertexDecision.UniversalDecorKit

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

variable {flip : Weld D → Bool}

structure Rims (flip : Weld D → Bool) where
  rim : F → List V2
  rich : ∀ i, Lock.Plate.Perimeter (rim i)
  old : F → XY → V2
  side : Weld D → Bool → V2
  inject : ∀ i, Function.Injective (old i)
  prior : ∀ q ∈ D.pins, old q.src q.left ∈ Lock.Plate.corners (rim q.src) ∧
    old q.dst q.right ∈ Lock.Plate.corners (rim q.dst)
  present : ∀ w j, side w j ∈ Lock.Plate.corners (rim (main flip w false))
  clear : ∀ w j x, (main flip w false,x) ∈ Exclusive.slots D.pins →
    side w j ≠ old (main flip w false) x
  separate : ∀ w v j k, main flip w false = main flip v false → side w j = side v k →
    w = v ∧ j = k

def Rims.port (r : Rims flip) : Port D → V2
  | .inl k =>
    let b := Exclusive.incidence D.pins k
    r.old b.1 b.2
  | .inr (w,j) => r.side w j

theorem used (D : Board F) (k : Key D × Bool) :
    Exclusive.incidence D.pins k ∈ Exclusive.slots D.pins := by
  obtain ⟨i,b⟩ := k
  refine Exclusive.slot_iff.mpr ⟨_,List.get_mem _ i,?_⟩
  cases b
  · exact .inr rfl
  exact .inl rfl

theorem Rims.distinct (r : Rims flip) (k : Key D × Bool) (w : Weld D) (j : Bool)
    (e : owner flip (.inl k) = owner flip (.inr (w,j))) :
    r.port (.inl k) ≠ r.port (.inr (w,j)) := by
  change (Exclusive.incidence D.pins k).1 = main flip w false at e
  have b := used D k
  let z := Exclusive.incidence D.pins k
  have q : (z.1,z.2) ∈ Exclusive.slots D.pins := b
  change z.1 = _ at e
  change r.old z.1 z.2 ≠ r.side w j
  rw [e] at q ⊢
  exact (r.clear w j _ q).symm

theorem Rims.once (r : Rims flip) (a : Exclusive.Clear D.pins) (i j : Port D)
    (e : owner flip i = owner flip j) (p : r.port i = r.port j) : i = j := by
  rcases i with k|⟨w,b⟩ <;> rcases j with l|⟨v,c⟩
  · have t : (Exclusive.incidence D.pins k).1 = (Exclusive.incidence D.pins l).1 := e
    simp only [Rims.port,t] at p
    exact congrArg Sum.inl (a.injective (Prod.ext t (r.inject _ p)))
  · exact (r.distinct _ _ _ e p).elim
  · exact (r.distinct _ _ _ e.symm p.symm).elim
  have q := r.separate w v b c e p
  exact congrArg Sum.inr (Prod.ext q.1 q.2)

def Rims.base (r : Rims flip) (a : Exclusive.Clear D.pins) : Base flip where
  rim := r.rim
  rich := r.rich
  point := r.port
  mem := by
    rintro (⟨i,_|_⟩|⟨w,b⟩)
    · exact (r.prior _ (List.get_mem _ i)).2
    · exact (r.prior _ (List.get_mem _ i)).1
    exact r.present w b
  once := r.once a

theorem Rims.pins (r : Rims flip) (L : ℚ) (d : ℕ) (i : Key D) :
    joint L r.port (.inl (.inl i) : End D d) = r.old (D.pins.get i).src (D.pins.get i).left ∧
    joint L r.port (.inr (.inl i) : End D d) = r.old (D.pins.get i).dst (D.pins.get i).right :=
  ⟨rfl,rfl⟩

theorem Rims.attachments (r : Rims flip) (L : ℚ) (d : ℕ) (w : Weld D) (j : Bool) :
    joint L r.port (.inr (.inr (w,j,last d)) : End D d) = r.side w j :=
  port_joint L r.port d (.inr (w,j))

end VertexDecision.Universal.Decor
