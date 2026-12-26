import VertexDecision.UniversalBounds

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build ETR RealSystem Relation
open scoped Classical

variable {F : Type} [Fintype F] {D : Board F} {M : F → Motion}
    {l m k : ℕ} {root : F}

def Board.near (D : Board F) (m : ℕ) (M : F → Motion) : Prop :=
  D.layout M ∧ ∀ w ∈ D.welds, Ten.Coupled m (array (M w.1)) (array (M w.2))

theorem Board.encode_centered (small : D.Small l) (fs : List F)
    (conn : ∀ i, ReflTransGen D.adj root i) (h : D.layout M) :
    ∃ x, (D.formula fs).eval x ∧ Bounded x (2^(Fintype.card F+l+2)) ∧
      ∀ i, Ten.read x (entry i) = array (M i) := by
  let Q := recenter M (M root).shift
  obtain ⟨x,e,v,g⟩ := (h.center (M root).shift).pack_ok fs
  refine ⟨x,v,?_,e.matrix⟩
  · let B : ℝ := 2^(Fintype.card F+l+2)
    have big : 1 ≤ B := one_le_pow₀ (by norm_num)
    have unit {z : V2} (a : sq2 z = 1) (b : Bool) : |part b z| ≤ B := by
      obtain ⟨u,w⟩ := unit_component a
      cases b
      · exact u.trans big
      exact w.trans big
    rintro ⟨t,b⟩
    suffices a : |part b (extract x t)| ≤ B by cases b <;> exact a
    rcases t with i|⟨i,_|_⟩|⟨i,j⟩
    · rw [(e i).1]
      exact h.shift_bound small conn b i
    · rw [show Sum.inr (Sum.inl (i,false)) = axis i false from rfl,(e i).2.1]
      exact unit (Q i).basis.first b
    · rw [show Sum.inr (Sum.inl (i,true)) = axis i true from rfl,(e i).2.2]
      exact unit (Q i).basis.second b
    · exact unit (g i j) b
theorem Board.physical (small : D.Small l) (fs : List F)
    (conn : ∀ i, ReflTransGen D.adj root i) (h : D.near m M) :
    (D.reference small fs).physical m := by
  obtain ⟨x,v,b,e⟩ := Board.encode_centered small fs conn h.1
  refine ⟨x,v,b,?_⟩
  intro p hp
  change Ten.Coupled m (Ten.read x (entry p.1)) (Ten.read x (entry p.2))
  rw [e,e]
  exact h.2 p hp

def budget (n k p w l : ℕ) :=
  Distance.precision ((n+(n*2+n*n))*2) (cost n k p) l (n+l+2) (4*w)

def Board.limit (D : Board F) (k l : ℕ) :=
  budget (Fintype.card F) k D.pins.length D.welds.length l

def faces (F : Type) [Fintype F] : List F := Finset.univ.toList

theorem Board.reference_length (small : D.Small l) (arity : ∀ i, (D.corners i).length ≤ k) :
    (D.reference small (faces F)).length ≤ D.limit k l := by
  have h := Distance.precision_mono (n:=Fintype.card (Name F)) (l:=l)
    (b:=Fintype.card F+l+2) (r:=4*D.welds.length) (D.size (faces F) arity)
  simpa only [Ten.Reference.length,reference,limit,budget,faces,Finset.length_toList,
    Finset.card_univ,Name,Key,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool] using h

theorem Board.recover (small : D.Small l) (arity : ∀ i, (D.corners i).length ≤ k)
    (conn : ∀ i, ReflTransGen D.adj root i)
    (length : D.limit k l ≤ m+3) (h : D.near m M) : ∃ N, D.rigid N :=
  (Board.exact_iff small (faces F) (by simp [faces])).mp
    ((D.reference small (faces F)).solve
      ((Board.reference_length small arity).trans length) (Board.physical small _ conn h))

theorem Board.impossible (small : D.Small l) (arity : ∀ i, (D.corners i).length ≤ k)
    (conn : ∀ i, ReflTransGen D.adj root i) (length : D.limit k l ≤ m+3)
    (no : ¬ ∃ N, D.rigid N) : ¬ ∃ M, D.near m M :=
  fun ⟨_,w⟩ => no (Board.recover small arity conn length w)

theorem Board.close (small : D.Small l) (arity : ∀ i, (D.corners i).length ≤ k)
    (conn : ∀ i, ReflTransGen D.adj root i)
    (length : D.limit k l ≤ m+3) (h : D.layout M)
    (near : ∀ p ∈ D.welds, ∀ i j, |array (M p.2) i j - array (M p.1) i j| ≤
      Distance.accuracy (m+3)) : ∃ N, D.rigid N := by
  let t := D.reference small (faces F)
  obtain ⟨x,v,b,e⟩ := Board.encode_centered small (faces F) conn h
  let pairs := Ten.comparisons t.links t.start t.finish
  have len : Distance.precision (Fintype.card (Name F)) t.relation.size t.coeff t.box
      pairs.length ≤ m+3 := by
    rw [show pairs.length = 4*t.links.length from Ten.comparisons_length _ _ _]
    exact (Board.reference_length small arity).trans length
  have tight : ∀ p ∈ pairs, |x p.1 - x p.2| ≤ Distance.accuracy (m+3) := by
    apply (Ten.comparisons_iff t.links t.start t.finish
      (fun a b => |x a - x b| ≤ Distance.accuracy (m+3))).mpr
    intro p hp i j
    have a := near p hp i j
    rw [← e,← e] at a
    exact a
  obtain ⟨y,u,w⟩ := Distance.exact_from_weak t.relation t.weak t.bits v b pairs len tight
  apply (Board.exact_iff small (faces F) (by simp [faces])).mp
  refine ⟨y,u,?_⟩
  have r := (Ten.comparisons_iff t.links t.start t.finish (fun a b => y a = y b)).mp w
  exact fun p hp => funext fun i => funext (r p hp i)

end VertexDecision.Universal
