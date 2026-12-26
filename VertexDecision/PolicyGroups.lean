import VertexDecision.VariantReduction

noncomputable section
namespace VertexDecision.PolicyPrint
open Flare Variants Relation

variable {F V : Type} {u : F → V → Prop} {z : F → V → V2} {j : V → F → F → Prop}

def ByCode (u : F → V → Prop) (c : F → V → ℝ) (v : V) (f g : F) : Prop :=
  u f v ∧ u g v ∧ c f v = c g v

theorem ByCode.symm {c : F → V → ℝ} {v : V} {f g : F}
    (h : ByCode u c v f g) : ByCode u c v g f :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem ByCode.trans {c : F → V → ℝ} {v : V} {f g k : F}
    (a : ByCode u c v f g) (b : ByCode u c v g k) : ByCode u c v f k :=
  ⟨a.1,b.2.1,a.2.2.trans b.2.2⟩

theorem represent [Fintype F] (g : Groups u z j) :
    ∃ c, j = ByCode u c := by
  classical
  let e := Fintype.equivFin (F → Bool)
  let row := fun (f : F) (v : V) (i : F) => decide (j v f i)
  let c := fun f v => ((e (row f v)).val : ℝ)
  have eq (v : V) (a b : F) : c a v = c b v ↔ row a v = row b v := by
    constructor
    · exact fun h => e.injective (Fin.ext (Nat.cast_injective h))
    exact fun h => congrArg (fun t => ((e t).val : ℝ)) h
  refine ⟨c,funext fun v => funext fun a => funext fun b => propext ?_⟩
  constructor
  · intro h
    obtain ⟨ha,hb,_⟩ := g.matchAt v a b h
    refine ⟨ha,hb,(eq v a b).mpr (funext fun i => ?_)⟩
    have same : j v a i ↔ j v b i :=
      ⟨g.transitive _ _ _ _ (g.symmetric _ _ _ h),g.transitive _ _ _ _ h⟩
    simp only [row,same]
  rintro ⟨_,hb,h⟩
  have t := congrFun ((eq v a b).mp h) b
  simpa only [row,decide_eq_true (g.reflexive _ _ hb),decide_eq_true_eq] using t

def Positioned (u : F → V → Prop) (z : F → V → V2) (c : F → V → ℝ) : Prop :=
  ∀ v a b, ByCode u c v a b → z a v = z b v

def Linked (u : F → V → Prop) (c : F → V → ℝ) (a b : F) := ∃ v, ByCode u c v a b

def Witness (p : Policy) (data : Frame F V) (u : F → V → Prop) (z : F → V → V2)
    (root : F) (c : F → V → ℝ) (r : F → ℝ) : Prop :=
  Positioned u z c ∧ Parents (Linked u c) root r ∧
  (p.faceUp = true → Up data z) ∧
  (p.surface = true → OnSurface data (ByCode u c)) ∧
  (p.fan = true → Fan data z (ByCode u c)) ∧
  (p.planar = true → InPlane data z (ByCode u c))

theorem witness_iff [Fintype F] (p : Policy) (data : Frame F V) (root : F) :
    LocalRules p data u z ↔ ∃ c r, Witness p data u z root c r := by
  constructor
  · rintro ⟨j,g,keep⟩
    obtain ⟨c,rfl⟩ := represent g
    obtain ⟨r,par⟩ := exists_parents (Linked u c) root (g.connected root)
    exact ⟨c,r,fun v a b e => (g.matchAt v a b e).2.2,par,keep⟩
  rintro ⟨c,r,pos,par,keep⟩
  refine ⟨ByCode u c,⟨?_,?_,?_,?_,?_⟩,keep⟩
  · exact fun _ _ h => ⟨h,h,rfl⟩
  · exact fun _ _ _ h => h.symm
  · exact fun _ _ _ _ a b => a.trans b
  · exact fun v a b e => ⟨e.1,e.2.1,pos v a b e⟩
  apply connected_of_parents (Linked u c) _ par
  rintro _ _ ⟨v,e⟩
  exact ⟨v,e.symm⟩

end VertexDecision.PolicyPrint
