import VertexDecision.WallLaunch
import VertexDecision.PlaneTest
import VertexDecision.DiskInstall

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Branches DiskSection Relation

variable {U : Type} {P : Start U → V3 → Prop} {p : V3} {o : V2} {B : ℝ}
    {r : Bool → V3} {a : U}

structure Foothold (P : Start U → V3 → Prop) (a : U) (p : V3)
    (o : V2) (B : ℝ) (d : Development (fun u => P (.inl u))) : Prop where
  connected : d.connected
  attached : P (.inl a) p
  at_root : d.place a p = o
  east : ∀ u x, P (.inl u) x → o.1 ≤ (d.place u x).1
  bound : ∀ u x, P (.inl u) x → |(d.place u x).2-o.2| ≤ B

variable {d : Development (fun u => P (.inl u))}
    {f : Bool → V3 → V2} (board : Foothold P a p o B d)
    (wing : ∀ b, Wing (P (.inr b)) p (r b) b o B (f b))

theorem separate {S T : V3 → Prop} {g h : V3 → V2}
    (n : V2) (nz : n ≠ 0) (b : ℝ)
    (x : ∀ v, S v → dot2 n (g v) ≤ b) (y : ∀ v, T v → b ≤ dot2 n (h v)) :
    Disjoint (_root_.interior (polygon S g)) (_root_.interior (polygon T h)) := by
  apply (separation_iff _ _).mpr
  refine .inr (.inr ⟨n,b,nz,?_,?_⟩)
  · rintro _ ⟨v,t,rfl⟩
    exact x _ t
  · rintro _ ⟨v,t,rfl⟩
    exact y _ t

include board wing

theorem join_wings :
    ∃ D : Development P, D.connected ∧ D.place = Sum.elim d.place f := by
  let g := Sum.elim d.place f
  let contact (i j : Start U) := ∃ x, P i x ∧ P j x ∧ g i x = g j x
  have wings : Disjoint (_root_.interior (polygon (P (.inr false)) (f false)))
      (_root_.interior (polygon (P (.inr true)) (f true))) := by
    apply separate (0,1) (by norm_num) o.2
    · intro v hv
      have h := (wing false).away v hv
      norm_num [side,polarity,dot2] at h ⊢
      linarith
    · intro v hv
      have h := (wing true).away v hv
      norm_num [side,polarity,dot2] at h ⊢
      linarith
  have halves (i : U) (j : Bool) :
      Disjoint (_root_.interior (polygon (P (.inr j)) (f j)))
        (_root_.interior (polygon (P (.inl i)) (d.place i))) := by
    apply separate (1,0) (by norm_num) o.1
    · simpa [dot2] using (wing j).west
    · simpa [dot2] using board.east i
  have step (b : Bool) : contact (.inl a) (.inr b) :=
    ⟨p,board.attached,(wing b).foot,board.at_root.trans (wing b).origin.symm⟩
  have path (i j : U) : ReflTransGen contact (.inl i) (.inl j) :=
    ReflTransGen.lift Sum.inl (fun _ _ h => d.contact _ _ h) _ _ (board.connected i j)
  have back (b : Bool) : contact (.inr b) (.inl a) :=
    ⟨p,(wing b).foot,board.attached,(wing b).origin.trans board.at_root.symm⟩
  refine ⟨⟨g,?_,?_,contact,fun _ _ h => h⟩,?_,rfl⟩
  · rintro (i|i)
    · exact d.rigid i
    · exact (wing i).metric
  · rintro (i|i) (j|j) h
    · exact d.apart i j (fun e => h (congrArg Sum.inl e))
    · exact (halves i j).symm
    · exact halves j i
    · cases i <;> cases j <;> first | contradiction | exact wings | exact wings.symm
  · rintro (i|i) (j|j)
    · exact path i j
    · exact (path i a).tail (step j)
    · exact (path a j).head (back i)
    · exact (ReflTransGen.single (back i)).tail (step j)

theorem join_support (D : Development P) (eq : D.place = Sum.elim d.place f)
    (b : Bool) : Cell.Support (points D) (D.place (.inr b) (r b)) (0,polarity b) := by
  refine ⟨⟨.inr b,r b,(wing b).tip,rfl⟩,?_,?_⟩
  · intro e
    have t := (unit b)
    rw [show polarity b = 0 from congrArg Prod.snd e,abs_zero] at t
    norm_num at t
  rintro _ ⟨i,v,h,rfl⟩
  rw [eq]
  have t : side b o (Sum.elim d.place f i v) ≤ side b o (f b (r b)) := by
    cases i with
    | inl j =>
      apply le_trans _ (wing b).high
      have z := abs_le.mp (board.bound j v h)
      cases b <;> simp only [Sum.elim_inl,side,polarity,ite_true,Bool.false_eq_true,ite_false] <;>
        linarith
    | inr j =>
      by_cases g : j = b
      · subst j
        exact (wing b).support v h
      apply le_trans _ ((wing b).away _ (wing b).tip)
      have z := (wing j).away v h
      cases b <;> cases j <;> first | contradiction |
        (simp [side,polarity] at z ⊢; linarith)
  simp only [side,dot2,zero_mul,zero_add,Sum.elim_inr] at t ⊢
  linarith

end VertexDecision.Cap.WallLine
