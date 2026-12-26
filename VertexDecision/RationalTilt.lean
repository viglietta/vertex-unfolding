import VertexDecision.Shear
import VertexDecision.Integer

noncomputable section
namespace VertexDecision.Tilt
open Flare
open scoped Classical

abbrev P2 := ℚ × ℚ
abbrev P3 := ℚ × ℚ × ℚ

def real2 (p : P2) : V2 := (p.1,p.2)

def real3 : P3 →+ V3 where
  toFun p := (p.1,p.2.1,p.2.2)
  map_zero' := by simp
  map_add' a b := by simp

theorem real_plan (d : ℚ) (n p : P2) :
    real3 (plan d n p) = plan (d:ℝ) (real2 n) (real2 p) := by
  simp [real3,real2,plan,ratio,denom,cosine,scale]

theorem real_compress (d : ℚ) (p : P3) :
    real3 (compress d p) = compress (d:ℝ) (real3 p) := by
  simp [real3,compress,scale]

variable {V E : Type} [Fintype E] (G : Cap.Links V E)
  (l r : E → P2) (n : V → P2)

def manufacture (d : ℚ) (v : V) (p : P2) : P3 :=
  compress d (G.place l r (fun u => plan d (n u)) v p)

theorem actual (d : ℚ) (v : V) (p : P2) :
    real3 (manufacture G l r n d v p) =
    spatial G (real2 ∘ l) (real2 ∘ r) (real2 ∘ n) (d:ℝ) v (real2 p) := by
  simp only [manufacture,spatial,layout,real_compress,Cap.Links.place,Cap.Links.displacement,
    map_add,map_sum,real_plan,Function.comp_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [real_plan]

theorem manufactured_pins (tree : G.Tree) (d : ℚ) (e : E) :
    manufacture G l r n d (G.left e) (l e) = manufacture G l r n d (G.right e) (r e) := by
  unfold manufacture
  rw [G.joints _ _ _ tree]

theorem manufactured_metric (d : ℚ) (v : V) (p q : P2) :
    sq3 (real3 (manufacture G l r n d v p) - real3 (manufacture G l r n d v q)) =
      sq2 (real2 p - real2 q) := by
  rw [actual,actual,distances]

def output (p : P3) (k : Fin 3) : Dilation.Fraction :=
  let r := if k = 0 then p.1 else if k = 1 then p.2.1 else p.2.2
  ⟨r.num,r.den,r.den_pos⟩

theorem as_input {A : Type} (P : A → P3) :
    Dilation.positions (output ∘ P) = real3 ∘ P := by
  funext a
  simp [Dilation.positions,Dilation.Fraction.real,output,real3,Rat.cast_def]

end VertexDecision.Tilt
