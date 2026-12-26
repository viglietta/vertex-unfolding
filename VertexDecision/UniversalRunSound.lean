import VertexDecision.UniversalRunEmit

noncomputable section
namespace VertexDecision.Universal.Stock
open Flare Tilt Ten Cap
open VertexMachine.UniversalRun
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {m : ℕ} {L : ℚ}

def shown (L : ℚ) (m : ℕ) (p : Piece m) := cloud (boundary L m p)

theorem shown_eq (L : ℚ) (m : ℕ) (p : Piece m) :
    shown L m p = Lock.Plate.corners (rim L m p) := by
  rw [← boundary_exact]
  ext z
  simp [shown,cloud,Lock.Plate.corners]

def positions (L : ℚ) (m : ℕ) (X : Piece m → World.Pose) :=
  (∀ u v, u ≠ v →
    Disjoint (_root_.interior (convexHull ℝ ((X u).view '' shown L m u)))
      (_root_.interior (convexHull ℝ ((X v).view '' shown L m v)))) ∧
  (∀ t, (X ((graph m).left t)).view (real2 (outgoing L m t)) =
    (X ((graph m).right t)).view (real2 (incoming L m t)))

theorem rigid (P : World.Pose) (x y : V2) : sq2 (P.view x - P.view y) = sq2 (x-y) := by
  rw [← P.dual_sq]
  congr 1
  have a := P.axes.first
  have b := P.axes.second
  have c := P.axes.perp
  simp only [sq2,dot2] at a b c
  apply Prod.ext <;> simp [World.Pose.dual,World.Pose.view,Lock.place,dot2]
  · linear_combination (x.1-y.1)*a + (x.2-y.2)*c
  linear_combination (x.2-y.2)*b + (x.1-y.1)*c

theorem coupling (big : (40000:ℚ) ≤ L) {X : Piece m → World.Pose} (p : positions L m X) :
    Coupled m (World.matrix (X (.inl false))) (World.matrix (X (.inl true))) := by
  let g := fun a : (kit big m).Flag => (X a.1).view a.2.val
  have copy : (kit big m).pins.Copy (coord big m) g := by
    constructor
    · rintro ⟨u,x⟩ ⟨v,y⟩ e
      change u = v at e
      subst v
      exact rigid (X u) x.val y.val
    · intro u v ne
      have e (i : Piece m) : (kit big m).pins.printFace g i =
          convexHull ℝ ((X i).view '' shown L m i) := by
        rw [shown_eq]
        exact (kit big m).mark (f:=fun z => (X z).view) (fun _ _ => rfl) i
      rw [e,e]
      exact p.1 u v ne
    exact p.2
  have fit (u : Piece m) : (panel big m u).Fits g (X u) := by
    intro z hz
    change (X u).view z = (1:ℝ) • g (tag big m u z)
    change z ∈ Lock.Plate.corners (rim L m u) at hz
    rw [one_smul,tag,dite_eq_left hz]
  exact (assembly big m).joint.read copy (fit _) (fit _)

theorem snap (a : VertexMachine.UniversalRun.Data) (big : (40000:ℚ) ≤ L)
    {root : Fin a.n} {M : Fin a.n → Trace.Build.Motion}
    (conn : ∀ i, Relation.ReflTransGen a.D.adj root i)
    (layout : a.D.layout M)
    (weld : ∀ w ∈ a.D.welds, ∃ X : Piece a.height → World.Pose,
      positions L a.height X ∧ World.matrix (X (.inl false)) = array (M w.1) ∧
        World.matrix (X (.inl true)) = array (M w.2)) : ∃ N, a.D.rigid N := by
  apply a.recover conn
  refine ⟨layout,?_⟩
  intro w hw
  obtain ⟨X,s,l,r⟩ := weld w hw
  rw [← l,← r]
  exact coupling big s

end VertexDecision.Universal.Stock
