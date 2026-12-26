import VertexDecision.Bracing

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ} {z : Slot}
    {i j : ℕ} {u v : Fin 8}

namespace Scene

variable (A : Scene Q s k)

def atShift (v : Node) := shift (A.motion v).go

theorem read_pair (tiny : Tiny s) (use : z.used (n+3*m)) {t : Test}
    (l : code Q z 0 = some (.check t)) (r : code Q z 1 = some (.check t))
    (zero : t.rise k = 0) :
    let a := A.atShift z.left
    let b := A.atShift z.right
    let u := tangentFrame (tangent z) (transverse z)
    let v := transverse z
    facing s (focus z 0) u v (focus z 0 + (b-a)) u v 0 t.skew ∧
    facing s (focus z 1) (-u) (-v) (focus z 1 + (b-a)) (-u) (-v) 0 t.skew := by
  obtain ⟨u,v⟩ := endpoints use
  have x := A.compare_parallel use l (A.parallel tiny u) (A.parallel tiny v)
  have y := A.compare_parallel use r (A.parallel tiny u) (A.parallel tiny v)
  obtain ⟨a,b,c,d,_⟩ := axes_at z
  simpa only [atShift,shift,Motion.go_zero,zero,a,b,c,d,zero_smul,sub_zero] using And.intro x y

theorem incline (tiny : Tiny s) (use : z.used (n+3*m)) (swap : z.swap = false)
    (l : code Q z 0 = some (.check .slant)) (r : code Q z 1 = some (.check .slant)) :
    Inclined z s (A.atShift z.left) (A.atShift z.right) := by
  have a := A.read_pair tiny use l r rfl
  simpa only [tangent,transverse,tangentFrame,swap,Bool.false_eq_true,ite_false,Slide.N,
    Slide.E,zero_ne_one,Test.skew,Inclined] using a

theorem link (tiny : Tiny s) (a : i < n+3*m) (b : j < n+3*m) :
    Upright (.link i j) s (shifts A.W i j) (shifts A.F (i+1) (j+1)) := by
  have e := A.read_pair tiny (z := .link i j) ⟨a,b⟩ (t := .zero) rfl rfl rfl
  simp only [tangent,transverse,tangentFrame,Slot.swap,ite_true,Slide.E,neg_neg] at e
  exact e

theorem half (tiny : Tiny s) (a : i < n+3*m) (b : j < n+3*m) :
    Inclined (.lower i j) s (shifts A.F i j) (shifts A.W i j) :=
  A.incline tiny (z := .lower i j) ⟨a,b⟩ rfl rfl rfl

theorem along (tiny : Tiny s) (i : ℕ) (h : i < n+3*m) :
    (A.motion (.main (i+1) 0)).shift - (A.motion (.main i 0)).shift =
      (xx (shifts A.F) i,0) := by
  have y := (A.braced tiny).row i h 0 (Nat.zero_le _)
  have eq := (horizontal (A.read_all tiny i 0 h.le (Nat.zero_le _)) (y.read tiny.1 tiny.sm)).2.1
  change (shift (A.F (i+1) 0)).2 = (shift (A.F i 0)).2 at eq
  have x : shift (A.F (i+1) 0) - shift (A.F i 0) = (xx (shifts A.F) i,0) := by
    apply Prod.ext
    · rfl
    · simp [eq]
  simpa only [F,shift,Motion.go_zero] using x

theorem stop_pair (tiny : Tiny s) (a : i < n+3*m)
    {l r : Test}
    (x : code Q (.across i 0) u = some (.check l))
    (y : code Q (.across i 0) v = some (.check r))
    (lo : U (.across i 0) u = -N ∧ V (.across i 0) u = E ∧ l.skew = 0)
    (hi : U (.across i 0) v = N ∧ V (.across i 0) v = -E ∧ r.skew = 0) :
    Stops s i (xx (shifts A.F) i) (l.rise k) (-(r.rise k)) u v := by
  have use : (Slot.across i 0).used (n+3*m) := ⟨a,Nat.zero_le _⟩
  obtain ⟨c,d⟩ := endpoints use
  have g := A.compare_parallel use x (A.parallel tiny c) (A.parallel tiny d)
  have p := A.compare_parallel use y (A.parallel tiny c) (A.parallel tiny d)
  simp only [Slot.left,Slot.right,A.along tiny i a,lo.1,lo.2.1,lo.2.2,hi.1,hi.2.1,hi.2.2] at g p
  simpa [Stops,lowerPanel,upperPanel,E] using And.intro g p

theorem master (tiny : Tiny s) (i : Fin n) :
    Stops s i.val (xx (shifts A.F) i.val) (k/2) (2*k) 4 5 ∧
      Inclined (.diagonal i.val i.val) s (shifts A.F i.val i.val)
        (shifts A.F (i.val+1) (i.val+1)) := by
  have a : i.val < n+3*m := by omega
  constructor
  · have x : code Q (.across i.val 0) 4 = some (.check .low) := by simp [code,i.isLt]
    have y : code Q (.across i.val 0) 5 = some (.check .high) := by simp [code,i.isLt]
    simpa only [Test.rise,neg_neg] using A.stop_pair tiny a x y
      (by norm_num [U,V,firstPort,Port.tangent,Port.outward,Port.direction,choice,designs,
        Slot.swap,Pole.unit,E,N,perp,Test.skew])
      (by norm_num [U,V,firstPort,Port.tangent,Port.outward,Port.direction,choice,designs,
        Slot.swap,Pole.unit,E,N,perp,Test.skew])
  · exact A.incline tiny (z := .diagonal i.val i.val) ⟨a,a⟩ rfl
      (by simp [code,i.isLt,pair]) (by simp [code,i.isLt,pair])

theorem unit (tiny : Tiny s) (a : i < n)
    (h : VertexDecision.Array.Task.choose Q (.across i 0) = some (.unit i)) :
    Stops s i (xx (shifts A.F) i) k k 6 7 := by
  have x : code Q (.across i 0) 6 = some (.check .lower) := by simp [code,a,h]
  have y : code Q (.across i 0) 7 = some (.check .upper) := by simp [code,a,h]
  simpa only [Test.rise,neg_neg] using A.stop_pair tiny (by omega) x y
    (by norm_num [U,V,firstPort,Port.tangent,Port.outward,Port.direction,choice,designs,
      Slot.swap,Pole.unit,E,N,perp,Test.skew])
    (by norm_num [U,V,firstPort,Port.tangent,Port.outward,Port.direction,choice,designs,
      Slot.swap,Pole.unit,E,N,perp,Test.skew])

end Scene
end VertexDecision.Trace.Build
