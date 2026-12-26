import VertexDecision.DiskRational
import VertexDecision.DiskTransfer
import VertexDecision.DiskSpare

noncomputable section
namespace VertexDecision.DiskSection
open Flare Cap Cap.Links DiskMap DiskArms
open Branches (triangle FlatPanel Filler Stock Dock FiniteFace)
open scoped Classical

variable {U D E : Type}

structure Seats (G : Links D E) where
  atRim : End E → Fin 3
  num : End E → Fin 8
  unique : Function.Injective (fun u => (G.port u,atRim u,num u))

structure CopyAt (ε : ℝ) (wall : V3 → Prop) (x y : V3) : Prop where
  corners : FiniteFace wall
  first : wall x
  second : wall y
  support : ∃ g : V3 → V2, (∀ a b, wall a → wall b → sq2 (g a-g b) = sq3 (a-b)) ∧
    Cell.Almost (g '' {p | wall p}) (g x) (g y) ε

theorem CopyAt.swap {ε : ℝ} {wall : V3 → Prop} {x y : V3} (h : CopyAt ε wall x y) :
    CopyAt ε wall y x := by
  obtain ⟨g,rigid,n,m,a,b,k,z⟩ := h.support
  have dot : dot2 m n = dot2 n m := by simp [dot2,mul_comm]
  have det : Plane.det m n = -Plane.det n m := by unfold Plane.det; ring
  exact ⟨h.corners,h.second,h.first,g,rigid,m,n,b,a,dot ▸ k,by rwa [dot,det,abs_neg]⟩

variable {G : Links D E} {s : E} {M q L t B : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3}

namespace Seats

def point (r : Seats G) (rim : D → Fin 3 → V3) (u : End E) :=
  rim (G.port u) (r.atRim u)

def pick (r : Seats G) (b : Batch D) (u : End E) :=
  reserve ((b.sort (G.port u)).symm (r.atRim u)) (r.num u)

def dock (r : Seats G) (tree : G.Tree) (s : E) (b : Batch D) : Dock D E where
  G := G
  tree := tree
  s := s
  slot := r.pick b
  injective := by
    intro u v e
    have a := reserves_inj (congrArg Prod.snd e)
    have p : G.port u = G.port v := congrArg Prod.fst e
    have eq : (b.sort (G.port u)).symm (r.atRim u) =
        (b.sort (G.port v)).symm (r.atRim v) := a.1
    rw [p] at eq
    exact r.unique (Prod.ext p (Prod.ext ((b.sort _).symm.injective eq) a.2))

def supports (r : Seats G) (walls : Shell.Core U E → V3 → Prop) (rim : D → Fin 3 → V3)
    (s : E) (M : ℝ) :=
  ∀ e, e ≠ s → CopyAt (tilt M) (walls (Shell.filler e)) (r.point rim (e,false)) (r.point rim (e,true))

theorem supported (r : Seats G) (h : r.supports walls rim s M) (u : End E) (ne : u.1 ≠ s) :
    CopyAt (tilt M) (walls (Shell.filler u.1)) (r.point rim u) (r.point rim (opp u)) := by
  rcases u with ⟨e,_|_⟩
  · exact h e ne
  · exact (h e ne).swap

end Seats

namespace Batch

def low (b : Batch D) (d : D) (i : Index) := (b.chart d).point (b.t d) i
def high (b : Batch D) (d : D) (i : Index) := b.low d (next i)
def side (b : Batch D) (d : D) (i : Index) := (b.chart d).lateral (b.t d) i

theorem seat (h : b.Valid M q walls rim rank) (r : Seats G) (u : End E) :
    let i := r.pick b u
    triangle (r.point rim u) (b.low (G.port u) i) (b.high (G.port u) i) =
      b.side (G.port u) i := by
  have occ := reservation ((b.sort (G.port u)).symm (r.atRim u)) (r.num u)
  have first : orig (r.pick b u) = _ := occ.1
  have last : orig (next (r.pick b u)) = _ := occ.2
  have foot (j : Index) (e : orig j = (b.sort (G.port u)).symm (r.atRim u)) :
      (b.chart (G.port u)).foot j = r.point rim u := by
    rw [Chart.foot_eq,(h.ready _).exact,Function.comp_apply]
    change rim _ (b.sort _ (orig j)) = _
    rw [e,Equiv.apply_symm_apply]
    rfl
  funext x
  simp only [side,Chart.lateral,triangle,foot _ first,foot _ last,or_self_left,low,high]

structure Lateral (M t : ℝ) (walls : Shell.Core U E → V3 → Prop) (rim : D → Fin 3 → V3)
    (b : Batch D) : Prop where
  flat : ∀ d i j, ∃ x y, FlatPanel (rim d j) (b.low d i) (b.high d i)
    (scale t) (tilt M) x y
  diameter : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ (scale t/2)^2

theorem lateral (h : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (bp : 0 < B) (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    (same : ∀ d, b.t d = t) (far : 2*M*B ≤ t) :
    Lateral M t walls rim b := by
  constructor
  · intro d i j
    have u := h.full_panel frame bp small (d := d) (by rw [same]; exact far) i j
    rw [← same d]
    exact u
  · have z : B ≤ scale t/2 := by
      unfold scale
      linarith only [bp,far,mul_le_mul_of_nonneg_right h.space.big bp.le]
    exact fun f x y a c => (small _ _ _ a c).trans (pow_le_pow_left₀ bp.le z 2)

end Batch

structure Kit (M q t : ℝ) (K : Subfield ℝ) (walls : Shell.Core U E → V3 → Prop)
    (rim : D → Fin 3 → V3) (rank : D → ℝ) (b : Batch D)
    {G : Links D E} (r : Seats G) (s : E) : Prop where
  tree : G.Tree
  valid : b.Valid M q walls rim rank
  charts : ∀ d, (b.chart d).Defined K
  field : q ∈ K
  same : ∀ d, b.t d = t
  lateral : Batch.Lateral M t walls rim b
  supports : r.supports walls rim s M

namespace Kit
variable {r : Seats G} (k : Kit M q t K walls rim rank b r s)

def stock : Stock D E where
  toDock := r.dock k.tree s b
  tip d := (k.charts d).choices (k.valid.ready d).valid k.field (k.valid.positive d)
  A := b.low
  C := b.high
  side := b.side
  wall e := walls (Shell.filler e)
  spare d i := by
    have a := k.lateral.flat d i (b.sort d (orig i))
    rw [← k.same d,← (k.valid.ready d).scale] at a
    have pos : (b.chart d).foot i = rim d (b.sort d (orig i)) := by
      rw [Chart.foot_eq,(k.valid.ready d).exact]; rfl
    rw [← pos] at a
    obtain ⟨p,h,l,u⟩ := Chart.spare (c := b.chart d) (k.valid.positive d) i a
    exact ⟨p.pack,p.develops,⟨(),h⟩,l,u,by change Nat.card Unit = 1; simp⟩
  attach u ne := by
    have h := r.supported k.supports u ne
    obtain ⟨copy,rigid,support⟩ := h.support
    let p : Filler := {
      shape := walls (Shell.filler u.1)
      corners := h.corners
      copy := copy
      rigid := rigid
      L := scale t
      ε := tilt M
      P := r.point rim u
      Q := r.point rim (opp u)
      first := h.first
      second := h.second
      diameter := fun x z => k.lateral.diameter _ _ _ z h.second
      supports := support
      A := b.low (G.port u) (r.pick b u)
      C := b.high (G.port u) (r.pick b u)
      B := b.low (G.port (opp u)) (r.pick b (opp u))
      E := b.high (G.port (opp u)) (r.pick b (opp u))
      child := k.lateral.flat _ _ _
      parent := k.lateral.flat _ _ _
    }
    exact ⟨p,rfl,Batch.seat k.valid r u,Batch.seat k.valid r (opp u),rfl,rfl,rfl,rfl⟩

theorem entry (a : Bool) :
    k.stock.entry (s,a) (r.point rim (s,a)) (scale t) (tilt M) :=
  ⟨Batch.seat k.valid r _,k.lateral.flat _ _ _⟩

theorem shape (W : D → V3) :
    k.stock.result walls W = ({b with W := W} : Batch D).faces walls := by
  funext f
  rcases f with f|⟨d,_|_,i⟩ <;> rfl

variable [Fintype U] [Fintype D] [Fintype E]
open Branches (Start initial Both points)
local notation "St" => initial walls s

def Supported (s : E) (r : Seats G) (walls : Shell.Core U E → V3 → Prop)
    (rim : D → Fin 3 → V3) (t M : ℝ) : Prop :=
  ∃ d : Development (initial walls s), d.connected ∧
    Cell.Almost (points d) (d.place (.inr false) (r.point rim (s,false)))
      (d.place (.inr true) (r.point rim (s,true))) (tilt M) ∧
    ∀ i x, initial walls s i x →
      sq2 (d.place i x-d.place (.inr true) (r.point rim (s,true))) ≤ (scale t/2)^2

include k in
theorem grow (count : Fintype.card E + 1 = Fintype.card D)
    (first : St (.inr false) (r.point rim (s,false)))
    (second : St (.inr true) (r.point rim (s,true))) :
    ∃ W : D → V3, (∀ d, Over K (W d)) ∧
      ({b with W := W} : Batch D).Valid M q walls rim rank ∧
      (Function.Injective (({b with W := W} : Batch D).faces walls) →
        Supported s r walls rim t M →
        ∃ d : Development (({b with W := W} : Batch D).faces walls), d.connected) := by
  obtain ⟨a,W,full,run⟩ := Branches.Stock.roots (k.entry false) (k.entry true) St
    (.inr false) (.inr true)
  refine ⟨W,fun d => (full.1 d).2,⟨k.valid.space,k.valid.ready,k.valid.positive,
    fun d => (full.1 d).1⟩,?_⟩
  rintro inj ⟨d,conn,support,diam⟩
  obtain ⟨_,_,panel⟩ := (k.entry false).2
  obtain ⟨R,orient⟩ := Branches.orient_filler d conn first second support panel.positive diam
  rw [← k.shape W] at inj ⊢
  exact full.transfer count (fun _ _ => rfl) inj (run _ orient)

end Kit
end VertexDecision.DiskSection
