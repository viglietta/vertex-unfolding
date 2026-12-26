import VertexDecision.JetLow

noncomputable section
namespace VertexDecision.Jet
open Flare Plane SmallRoot Compass Cap Cap.Pins Cap.Plates

def RootPair (n k : ℕ) (x : V2) : Prop := SmallRoot n k x.1 ∧ SmallRoot n k x.2

def normIndex (k : ℕ) := prodCost (sqrtCost (pair k)) k
def step (k : ℕ) := normIndex (inc k)
def tipIndex := step (step (step 1))

variable {n k l : ℕ} {a b : V2}

theorem step_up (k : ℕ) : k ≤ step k := by
  have p := rising k
  unfold step normIndex prodCost
  omega

theorem tip_pos : 1 ≤ tipIndex :=
  (step_up 1).trans ((step_up _).trans (step_up _))

theorem RootPair.ofRat (h : SmallRat2 n a) : RootPair n 1 a :=
  ⟨h.1.toRoot,h.2.toRoot⟩

theorem RootPair.next (h : RootPair n k a) : RootPair n (step k) a :=
  ⟨h.1.mono le_rfl (step_up _),h.2.mono le_rfl (step_up _)⟩

theorem RootPair.sub (h : RootPair n k a) (g : RootPair n k b) : RootPair n (inc k) (a-b) :=
  ⟨h.1.sub g.1,h.2.sub g.2⟩

theorem RootPair.unit (h : RootPair n k a) : RootPair n (normIndex k) (Compass.unit a) := by
  have sq : SmallRoot n (pair k) (sq2 a) := (h.1.mul h.1).add (h.2.mul h.2)
  exact ⟨sq.sqrt.inv.mul h.1,sq.sqrt.inv.mul h.2⟩

theorem RootPair.mid (h : RootPair n k a) (g : RootPair n k b) :
    RootPair n (step k) (Compass.mid a b) := by
  have q := h.sub g
  exact RootPair.unit (a := (-(a-b).2,(a-b).1)) ⟨q.2.neg,q.1⟩

variable {U K R : Type} {A : Pins U K R} {X : A.Bottom → V2}

theorem root_direction (q : ∀ b, SmallRat2 n (X b)) (v : Belt R) :
    RootPair n tipIndex (A.ray X v) := by
  have i (x : R) : RootPair n (step 1) (inputRay (A := A) X x) :=
    ((RootPair.ofRat (q _)).sub (RootPair.ofRat (q _))).unit
  have o (x : R) : RootPair n (step 1) (outputRay (A := A) X x) :=
    ((RootPair.ofRat (q _)).sub (RootPair.ofRat (q _))).unit
  have b (x : R) : RootPair n (step 1) (exitRay (A := A) X x) := o _
  rcases v with ⟨x,j⟩
  rcases phases j with rfl|rfl|rfl|rfl
  · exact (o (A.along.symm x)).next.next
  · exact (i x).next.next
  · exact (i x).next.mid ((i x).mid (b x))
  exact ((i x).mid (b x)).next

theorem inline {p : V2} (ne : a.1 ≠ b.1) (r : ℝ)
    (h : p = a + r • (b-a)) (u v H : ℝ) :
    WallLine.raise a b u v 0 p.1 H = p := by
  rw [h,WallLine.raise,WallLine.sits ne]
  ext <;> simp [WallLine.blend]

theorem fixed_pick (q : A.SpanX X) (t : ℝ) (v : Belt R) (f : v.2 = 0 ∨ v.2 = 1)
    (u z H : ℝ) :
    WallLine.raise (A.site X v.1) (A.site X (A.along v.1)) u z 0 (A.lowAt X t v).1 H =
    A.lowAt X t v := by
  rcases v with ⟨x,i⟩
  let a := A.site X x
  let b := A.site X (A.along x)
  change i=0 ∨ i=1 at f
  rcases f with rfl|rfl
  · rw [A.low_zero]
    apply inline (q x) (t*(Real.sqrt (sq2 (b-a)))⁻¹)
    exact by rw [inset,unit,mul_smul]
  rw [A.low_one]
  apply inline (q x) (1-t*(Real.sqrt (sq2 (a-b)))⁻¹)
  change inset b a t = a + _ • (b-a)
  ext <;> simp [inset,unit] <;> ring

end VertexDecision.Jet
