import VertexDecision.UniversalWideFrame

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Flare Trace Build Ten Ten.World Tilt
open VertexDecision.Universal.Lattice (read unit)
open Decor (Weld Rims Sound main anchor)
open VertexDecision.Array (Equation)
open Printer (PrintOrder)
open Wire (Sheet route)
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {sense : Sheet u h Q → Bool} (big : 40000 ≤ L)
    (s : TileTime.Stations L sense)

open Travel (Broad Profile)
open Regular (cell)
variable {v : Distance.Block Q}

open Relation Travel
open VertexDecision.Universal.Lattice (Parts LeadsOf Address owner endpiece)
open Wire (Frame)
variable (g : Profiles s)

abbrev EdgePath (g : Profiles s) :=
  ReflTransGen (Via (route u h Q).board (menu big s g).accepts)

theorem across {i j : Frame u h Q} (w : (Wire.frame u h Q).joined i j) :
    EdgePath big s g (.inl i) (.inl j) := by
  have path := w.path
  clear w
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨k,t,b⟩ := e
    have e := (route u h Q).old.pins k t
    apply ih.tail
    refine ⟨_,e,?_⟩
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl,enters big s g (Exclusive.slot_iff.mpr ⟨_,e,.inr rfl⟩)⟩
    exact .inr ⟨rfl,rfl,enters big s g (Exclusive.slot_iff.mpr ⟨_,e,.inl rfl⟩)⟩

abbrev central (h : 0 < u) (Q : Fin m → Equation (Fin n)) (v : Node) : Sheet u h Q :=
  .inl (Wire.center u h Q v)

theorem terminal (l : LeadsOf u h Q) :
    (route u h Q).pin l ∈ (route u h Q).board.pins := by
  have q : l ∈ faces (LeadsOf u h Q) := by simp [faces]
  exact List.mem_append_right _ (List.mem_map_of_mem (f:=(route u h Q).pin) q)

theorem approach (l : LeadsOf u h Q)
    (f : (menu big s g).accepts (.inr (endpiece l)) ((route u h Q).site l)) :
    EdgePath big s g (central h Q (owner l)) (.inr (endpiece l)) :=
  (across big s g (.symm _ _ (Wire.feed l))).tail ⟨_,terminal l,.inl ⟨rfl,rfl,f⟩⟩

theorem leave (l : LeadsOf u h Q) :
    EdgePath big s g (.inr (endpiece l)) (central h Q (owner l)) :=
  (across big s g (Wire.feed l)).head ⟨_,terminal l,.inr ⟨rfl,rfl,
    enters big s g (Exclusive.slot_iff.mpr ⟨_,terminal l,.inl rfl⟩)⟩⟩

def Forward (g : Profiles s) := ∀ z : Slot, z.used (n+3*m) → Build.code Q z 3 = some .hinge →
  EdgePath big s g (central h Q z.left) (central h Q z.right)

theorem centers (a : Forward big s g) (v : Node) (e : v.used (n+3*m)) :
    EdgePath big s g (central h Q (.main 0 0)) (central h Q v) := by
  have rise (j : ℕ) (b : j ≤ n+3*m) :
      EdgePath big s g (central h Q (.main 0 0)) (central h Q (.main 0 j)) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact (ih (by omega)).trans (a (.rise 0 j) ⟨Nat.zero_le _,b⟩ rfl)
  have line (i j : ℕ) (b : i ≤ n+3*m) (c : j ≤ n+3*m) :
      EdgePath big s g (central h Q (.main 0 0)) (central h Q (.main i j)) := by
    induction i with
    | zero => exact rise _ c
    | succ i ih => exact (ih (by omega)).trans (a (.across i j) ⟨b,c⟩ rfl)
  cases v with
  | main i j => exact line i j e.1 e.2
  | aux i j => exact (line (i+1) j e.1 e.2.le).trans (a (.rise (i+1) j) ⟨e.1,e.2⟩ rfl)

theorem all_frames (a : Forward big s g) (i : Frame u h Q) :
    EdgePath big s g (central h Q (.main 0 0)) (.inl i) := by
  obtain ⟨v,t,e⟩ := Wire.coverage u h Q i
  exact (centers big s g a v t).trans (across big s g (.symm _ _ e))

end VertexDecision.Universal.Fabric.Wide
