import VertexDecision.DyadicMarks
import VertexDecision.TargetGrid

namespace VertexDecision.Dyadic
open Flare Cap Cap.Pins Cap.Plates

abbrev Pair := Expr × Expr

def lift (a : ℚ × ℚ) : Pair := (.atom a.1,.atom a.2)
def minus (a b : Pair) : Pair := (a.1.add b.1.neg,a.2.add b.2.neg)
def unit (a : Pair) : Pair :=
  let w := ((a.1.mul a.1).add (a.2.mul a.2)).sqrt.inv
  (w.mul a.1,w.mul a.2)
def mid (a b : Pair) : Pair := unit ((minus a b).2.neg,(minus a b).1)

structure Models (n : ℕ) (a : Pair) (x : V2) : Prop where
  valid : a.1.ready n ∧ a.2.ready n
  first : a.1.val = x.1
  second : a.2.val = x.2

variable {n : ℕ} {a b : Pair} {x y : V2}

theorem Models.sub (u : Models n a x) (v : Models n b y) : Models n (minus a b) (x-y) := by
  refine ⟨⟨⟨u.valid.1,v.valid.1⟩,⟨u.valid.2,v.valid.2⟩⟩,?_,?_⟩ <;>
    simp [minus,Expr.val,u.first,u.second,v.first,v.second,sub_eq_add_neg]

theorem Models.unit (u : Models n a x) : Models n (Dyadic.unit a) (Compass.unit x) := by
  have q := And.intro (And.intro u.valid.1 u.valid.1) (And.intro u.valid.2 u.valid.2)
  refine ⟨⟨⟨q,u.valid.1⟩,⟨q,u.valid.2⟩⟩,?_,?_⟩ <;>
    simp [Dyadic.unit,Expr.val,u.first,u.second,Compass.unit,sq2,dot2]

theorem Models.mid (u : Models n a x) (v : Models n b y) : Models n (Dyadic.mid a b) (Compass.mid x y) := by
  have h := u.sub v
  exact (Models.unit (a:=((minus a b).2.neg,(minus a b).1)) (x:=(-(x-y).2,(x-y).1))
    ⟨⟨h.valid.2,h.valid.1⟩,congrArg Neg.neg h.second,h.first⟩)

variable {U K R : Type} (along back twin : R → R)

def enter (p : R → ℚ × ℚ) (x : R) :=
  unit (minus (lift (p x)) (lift (p (along x))))

def leave (p : R → ℚ × ℚ) (x : R) :=
  unit (minus (lift (p (along (along x)))) (lift (p (along x))))

def ray (p : R → ℚ × ℚ) : Belt R → Pair
  | (x,0) => leave along p (back x)
  | (x,1) => enter along p x
  | (x,2) =>
    let a := enter along p x
    mid a (mid a (leave along p (twin x)))
  | (x,3) => mid (enter along p x) (leave along p (twin x))

variable {A : Pins U K R} {X : A.Bottom → V2} {p : R → ℚ × ℚ}

theorem ray_models (x : ∀ b, SmallRat2 n (X b))
    (h : ∀ i, A.site X i = (((p i).1:ℝ),((p i).2:ℝ))) (v : Belt R) :
    Models n (ray A.along A.along.symm A.plates.twin p v) (A.ray X v) := by
  have g (i : R) : Models n (lift (p i)) (A.site X i) := by
    have a : SmallRat2 n (A.site X i) := x _
    rw [h i] at a ⊢
    exact ⟨a,rfl,rfl⟩
  have j (i) : Models n (enter A.along p i) (inputRay (A:=A) X i) :=
    ((g i).sub (g _)).unit
  have k (i) : Models n (leave A.along p i) (outputRay (A:=A) X i) :=
    ((g _).sub (g _)).unit
  rcases v with ⟨i,l⟩
  rcases phases l with rfl|rfl|rfl|rfl
  · exact k _
  · exact j _
  · exact (j i).mid ((j i).mid (k _))
  · exact (j i).mid (k _)

end VertexDecision.Dyadic
