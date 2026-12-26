import VertexDecision.Square

noncomputable section
namespace VertexDecision.Restrict
open VertexDecision.Array

abbrev PairAux := Fin 7 ⊕ (Bool × SqAux)
abbrev Aux := Option (Bool × PairAux)

variable {V W : Type} {X : W → ℝ} {c k i j : W} {u : PairAux → W} {x y : ℝ}

def pair (c k i j : W) (u : PairAux → W) : List (Equation W) :=
  let v := u ∘ Sum.inl
  [.add j (v 0) k,.add i j (v 1),.add i (v 0) (v 2),
   .add (v 3) (v 3) (v 1),.add (v 4) (v 4) (v 2)] ++
    square c k (v 3) (v 5) (fun n => u (.inr (false,n))) ++
    square c k (v 4) (v 6) (fun n => u (.inr (true,n)))

def pairValues (x y : ℝ) : PairAux → ℝ :=
  let h := (x+y)/2
  let d := (x-y)/2
  Sum.elim (fun n => match n.val with
    | 0 => Center (-y)
    | 1 => Center x+Center y
    | 2 => Center x+Center (-y)
    | 3 => Center h
    | 4 => Center d
    | 5 => Center (h^2)
    | _ => Center (d^2))
    fun z => if z.1 then sqValues d z.2 else sqValues h z.2

theorem halves (a : Small x) (b : Small y) : Small ((x+y)/2) ∧ Small ((x-y)/2) := by
  obtain ⟨l,r⟩ := abs_le.mp a
  obtain ⟨p,q⟩ := abs_le.mp b
  simp only [Small,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem pairValues_good (a : Small x) (b : Small y) (n : PairAux) : Good (pairValues x y n) := by
  obtain ⟨h,d⟩ := halves a b
  rcases n with n|⟨z,t⟩
  · fin_cases n
    · exact b.neg.good
    · exact a.total b
    · exact a.total b.neg
    · exact h.good
    · exact d.good
    · exact h.sq.good
    · exact d.sq.good
  · cases z
    · exact sqValues_good h t
    · exact sqValues_good d t

theorem run_pair (a : Small x) (b : Small y) (hc : X c = 3/4) (hk : X k = 3/2)
    (hi : X i = Center x) (hj : X j = Center y) (hu : ∀ n, X (u n) = pairValues x y n) :
    Runs X (pair c k i j u) := by
  obtain ⟨h,d⟩ := halves a b
  unfold pair
  rw [append,append]
  refine ⟨⟨?_,run_square h hc hk (hu _) (hu _) (fun n => hu _)⟩,
    run_square d hc hk (hu _) (hu _) (fun n => hu _)⟩
  simp [Equation.holds,hi,hj,hk,hu,pairValues,Center]
  repeat' apply And.intro
  all_goals ring

theorem pair_sound (hc : X c = 3/4) (hk : X k = 3/2)
    (h : Runs X (pair c k i j u)) :
    X (u (.inl 5)) - X (u (.inl 6)) = (X i-3/4)*(X j-3/4) := by
  unfold pair at h
  rw [append,append] at h
  obtain ⟨⟨q,a⟩,b⟩ := h
  have p := square_sound hc hk a
  have r := square_sound hc hk b
  simp only [Function.comp_apply] at p r
  simp only [cons,empty,and_true,Equation.holds,hk,Function.comp_apply] at q
  have z : X (u (.inl 3)) = (X i + X j)/2 := by linarith
  have t : X (u (.inl 4)) = (X i - X j)/2 + 3/4 := by linarith
  rw [p,r,z,t]
  unfold Center
  ring

def left (v : Aux → W) (n : PairAux) := v (some (false,n))
def right (v : Aux → W) (n : PairAux) := v (some (true,n))

def product (c k i j r t : W) (v : Aux → W) : List (Equation W) :=
  pair c k i j (left v) ++ pair c k r t (right v) ++
    [.add (left v (.inl 5)) (right v (.inl 6)) (v none),
     .add (left v (.inl 6)) (right v (.inl 5)) (v none)]

def productValues (x y z w : ℝ) : Aux → ℝ
  | none => Center (((x+y)/2)^2) + Center (((z-w)/2)^2)
  | some (false,n) => pairValues x y n
  | some (true,n) => pairValues z w n

variable {z w : ℝ} {r t : W} {v : Aux → W}

theorem productValues_good (a : Small x) (b : Small y) (d : Small z) (e : Small w) :
    ∀ n, Good (productValues x y z w n)
  | none => (halves a b).1.sq.total (halves d e).2.sq
  | some (false,n) => pairValues_good a b n
  | some (true,n) => pairValues_good d e n

theorem run_product (a : Small x) (b : Small y) (d : Small z) (e : Small w)
    (hc : X c = 3/4) (hk : X k = 3/2)
    (hi : X i = Center x) (hj : X j = Center y)
    (hr : X r = Center z) (ht : X t = Center w)
    (hv : ∀ n, X (v n) = productValues x y z w n) (eq : x*y = z*w) :
    Runs X (product c k i j r t v) := by
  unfold product
  rw [append,append]
  refine ⟨⟨run_pair a b hc hk hi hj (fun n => hv _),run_pair d e hc hk hr ht
    (fun n => hv _)⟩,?_⟩
  simp [Equation.holds,left,right,hv,productValues,pairValues,Center]
  linarith

theorem product_sound (hc : X c = 3/4) (hk : X k = 3/2)
    (h : Runs X (product c k i j r t v)) :
    (X i-3/4)*(X j-3/4) = (X r-3/4)*(X t-3/4) := by
  unfold product at h
  rw [append,append] at h
  obtain ⟨⟨a,b⟩,e⟩ := h
  rw [←pair_sound hc hk a,←pair_sound hc hk b]
  simp only [cons,empty,and_true,Equation.holds] at e
  linarith

end VertexDecision.Restrict
