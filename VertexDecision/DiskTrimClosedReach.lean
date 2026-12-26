import VertexDecision.DiskTrimClosed
import VertexDecision.DiskTrimShared
import VertexDecision.Reach

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare Relation
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

local notation "E26" => L.trimEdge special sel order chart C count g
local notation "U26" => L.trimUses special sel order chart C count g
local notation "Core" => L.coreEdge special sel order C count
local notation "Point" => trimPoint (V:=V) (B:=B) sel chart
local notation "Pt" => TrimV V P B sel
local notation "Old" => L.shellUses special sel order (standard sel) C count
local notation "OldE" => L.shellEdge special sel order (standard sel) C count

def retract : SurfaceV V P B sel → CoreV V P B sel
  | .inl (.inl v) => .inl v
  | .inl (.inr (d,_)) => socket sel d 0
  | .inr b => .inr b

omit [Fintype P] [Fintype T] in
theorem retract_old (x : CoreV V P B sel) : retract sel (original sel x) = x := by
  cases x <;> rfl

omit [Fintype P] [Fintype T] in
theorem retract_place (d : UnitDisk P sel) (i : DiskMap.Pt) :
    ∃ k, retract (V:=V) (B:=B) sel (onDisk sel (standard sel) d i) = socket sel d k := by
  rcases i with i|i
  · exact ⟨i,rfl⟩
  exact ⟨0,rfl⟩

theorem retract_edge (x y : SurfaceV V P B sel) (e : OldE x y) :
    ReflTransGen Core (retract sel x) (retract sel y) := by
  rcases x with x|x <;> rcases y with y|y
  · rcases e with ⟨u,v,h,rfl,rfl⟩|⟨d,u,v,_,rfl,rfl⟩
    · exact ReflTransGen.single (.inl ⟨_,_,h,rfl,rfl⟩)
    change ReflTransGen Core (retract sel (onDisk sel (standard sel) d u))
      (retract sel (onDisk sel (standard sel) d v))
    obtain ⟨i,a⟩ := retract_place (V:=V) (B:=B) sel d u
    obtain ⟨j,b⟩ := retract_place (V:=V) (B:=B) sel d v
    rw [a,b]
    by_cases ne : i = j
    · subst j
      exact .refl
    exact ReflTransGen.single (.inr ⟨d,_,_,.inl (.boundary i j ne),rfl,rfl⟩)
  · obtain ⟨w,rfl,rfl⟩ := e
    exact ReflTransGen.single ⟨w,rfl,rfl⟩
  · obtain ⟨w,rfl,rfl⟩ := e
    exact ReflTransGen.single ⟨w,rfl,rfl⟩
  exact ReflTransGen.single e

theorem core_connected (old : ∀ x y, ReflTransGen OldE x y) (x y : CoreV V P B sel) :
    ReflTransGen Core x y := by
  have path (a b : SurfaceV V P B sel) (h : ReflTransGen OldE a b) :
      ReflTransGen Core (retract sel a) (retract sel b) := by
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (L.retract_edge special sel order C count _ _ e)
  simpa only [retract_old] using path _ _ (old (original sel x) (original sel y))

theorem trim_connected_of_shell (old : ∀ x y, ReflTransGen OldE x y)
    (x y : Pt) : ReflTransGen E26 x y := by
  have reach (v : Pt) : ∃ a, ReflTransGen E26 (.inl a) v := by
    have band (d : UnitDisk P sel) (i : Trim.Index) :
        ReflTransGen E26 (.inl (socket sel d (chart d (Trim.orig (g d) i)))) (.inr (d,some i)) :=
      ReflTransGen.single (.inr ⟨d,_,_,.inl (.spoke i),rfl,rfl⟩)
    rcases v with v|⟨d,_|i⟩
    · exact ⟨v,.refl⟩
    · exact ⟨_,(band d 0).tail (.inr ⟨d,_,_,.inr (.peak 0),rfl,rfl⟩)⟩
    exact ⟨_,band d i⟩
  obtain ⟨a,u⟩ := reach x
  obtain ⟨b,v⟩ := reach y
  have rev : ReflTransGen E26 x (.inl a) := by
    induction u with
    | refl => exact .refl
    | tail _ e ih => exact ReflTransGen.head (L.trim_both special sel order chart C count g _ _ e) ih
  have mid : ReflTransGen E26 (.inl a) (.inl b) := by
    exact ReflTransGen.lift Sum.inl (fun x y e => .inl ⟨x,y,e,rfl,rfl⟩) _ _
      (L.core_connected special sel order C count old a b)
  exact (rev.trans mid).trans v

theorem trim_connected (allLow : Function.Surjective (L.base ∘ L.wall))
    (allFloor : Function.Surjective C.floor) (x y : Pt) :
    ReflTransGen E26 x y :=
  L.trim_connected_of_shell special sel order chart C count g
    (L.connected special sel order (standard sel) C count allLow allFloor) x y

end VertexDecision.Cap.Outline
