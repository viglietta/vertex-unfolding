import VertexDecision.UniversalAwningBoundary


noncomputable section
namespace VertexDecision.Universal.Awning
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit read)
open VertexDecision.Universal.Distance (Block Rail Box)
open Ten.World (Pose)
open Ten.Opening (Roof)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q}
    {x : XY} {p q : Pt} {i k : Sheet u h Q}


open Branches Ten.Opening
variable {d l : ℕ} {r δ : ℝ} {a : ℕ → Turn} {b j : Bool}
    {sense : Sheet u h Q → Bool} {z : V2}

open Distance (owner owner_used Bounded)
variable {s : ℝ} {D : Design Q s} {S : Tile (Regular.cell h v)}
    {T : Tile (Regular.cell h w)} {far : Bool} {l' : ℕ} {b' j' : Bool}
    {a' : ℕ → Turn} {δ' : ℝ}

open Wire (atPort way orig)
open Mouth (within cap project axial)

variable {A B : Set V2} {c : V2} {M : Sheet u h Q → Motion}

theorem separate {a : Pole} {o y : V2} {q m k : ℤ} {t : ℝ} (f : Box o r A) (k₁ : r < m/8)
    (at_axis : dot2 a.unit (o-c) = k) (g : q ≤ 8*k-m) (e : t = q/8)
    (receiver : cap a.unit (c+y) t B) :
    Disjoint (convexHull ℝ ((fun z => z+y) '' A)) (convexHull ℝ B) := by
  have i : (q:ℝ) ≤ 8*(k:ℝ)-m := by exact_mod_cast g
  apply split_line (-a.unit) (-t-dot2 a.unit (c+y))
  · rintro _ ⟨x,k,rfl⟩
    have l := (abs_le.mp ((axial a x o).trans (f x k))).1
    simp only [dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,
      Prod.snd_add] at l at_axis ⊢
    linarith only [l,at_axis,k₁,i,e]
  intro z p
  have b := receiver z p
  simp only [dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg] at b ⊢
  linarith only [b]

theorem corridor {w : Port} {m : ℤ} {y : V2} {t : RodKind}
    (f : Box (realPt (atPort w p + atPort w q)) r A) (k : r < m/8)
    (g : Mouth.guard t (p+q) m)
    (receiver : within (poleAt w) (focus w.slot w.num + y) B t) :
    Disjoint (convexHull ℝ ((fun z => z+y) '' A)) (convexHull ℝ B) := by
  obtain ⟨v,t'⟩ := project w p q
  cases t <;> simp only [Mouth.guard,within] at g receiver
  · exact separate f k v g (by norm_num) receiver
  · rcases g with u|⟨u,b⟩
    · exact separate f k v u (by norm_num) receiver.1
    rcases receiver.2 with z|z
    · exact separate f k v u (by norm_num) z
    exact separate f k t' b (by norm_num) z
  exact separate f k v g (by norm_num) receiver

theorem tracks (r : RodKind) (b : Bool) (i : Fin (Wire.extent r)) :
    Mouth.guard r (orig r b i.val + way r b i.val) 2 := by
  revert i
  cases r <;> cases b <;> decide +kernel

def within_site (D : Design Q s) (t : Wire.Site Q) (B : Set V2) :=
  within (poleAt t.1.port) (focus t.1.port.slot t.1.port.num + D.pos t.1.port.owns) B t.1.kind

theorem tile_safe (t : Wire.Site Q) {S : Tile (Regular.cell h (.inr t))}
    (p : Ready sense L (.inr t) S) (receiver : within_site D t B) :
    Disjoint (convexHull ℝ (stage D S)) (convexHull ℝ B) := by
  refine corridor (w:=t.1.port) (r:=7/8) (A:=corners S) ?_ ?_ (Mouth.path t.1.kind t.1.left t.2).1 receiver
  · have f (p : Pt) : realPt (p+p) = Trace.center p := by
      ext <;> simp [realPt,Trace.center] <;> ring
    rw [f]
    exact p.size
  norm_num

theorem track_safe (t : Wire.Site Q) (ok : Decorated d L a) (len : Short d L)
    (g : l ≤ d+3) (receiver : within_site D t B) :
    Disjoint (convexHull ℝ (layer D sense L (.inr (.inl t)) d a b j l)) (convexHull ℝ B) :=
  corridor (w:=t.1.port) (narrow (e:=.inr (.inl t)) (sense:=sense) (b:=b) (j:=j)
    ok len g) (by norm_num) (tracks t.1.kind t.1.left t.2) receiver

end VertexDecision.Universal.Awning

