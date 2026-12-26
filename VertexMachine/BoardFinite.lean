import VertexMachine.BoardTasks

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

variable {D E : Type}

def Small (w : A → Word) (f : A → D) : Prop :=
  ∀ g : D → A → Word, (∀ d, Fast w (g d)) → Fast w (fun x => g (f x) x)

theorem Small.const (d : D) : Small w (fun _ => d) := fun _ h => h d

theorem Small.post {f : A → D} (h : Small w f) (g : D → Word) :
    Fast w (fun x => g (f x)) := h (fun d _ => g d) (fun _ => Fast.const _)

theorem Small.map {f : A → D} (h : Small w f) (g : D → E) :
    Small w (fun x => g (f x)) := fun z p => h (fun d => z (g d)) (fun d => p (g d))

theorem Small.prod {f : A → D} {g : A → E} (a : Small w f) (b : Small w g) :
    Small w (fun x => (f x,g x)) :=
  fun z p => a (fun d x => z (d,g x) x)
    (fun d => b (fun e => z (d,e)) (fun e => p (d,e)))

theorem Small.bit {f : A → Bool} (p : Bit w f) : Small w f := by
  intro g h
  exact (p.branch (h true) (h false)).change fun x => by cases f x <;> rfl

theorem Small.bind {f : A → D} (h : Small w f) (g : D → A → E)
    (k : ∀ d, Small w (g d)) : Small w (fun x => g (f x) x) :=
  fun z p => h (fun d x => z (g d x) x) (fun d => k d z p)

theorem Small.change {f g : A → D} (h : Small w f) (e : ∀ x, f x = g x) : Small w g :=
  (funext e : f = g) ▸ h

theorem Small.branch {f : A → Bool} {g h : A → D} (p : Bit w f)
    (a : Small w g) (b : Small w h) : Small w (fun x => if f x then g x else h x) := by
  intro z q
  exact (p.branch (a z q) (b z q)).change fun x => by dsimp only; cases f x <;> rfl

theorem Small.fin {k : ℕ} {f : A → Fin k} (p : Len w (fun x => (f x).val)) :
    Small w f := by
  intro g h
  suffices ∀ l : List (Fin k), ∃ z, Fast w z ∧ ∀ x, f x ∈ l → z x = g (f x) x by
    obtain ⟨z,hz,e⟩ := this (List.finRange k)
    exact hz.change fun x => e x (List.mem_finRange _)
  intro l
  induction l with
  | nil => exact ⟨_, Fast.const [], by simp⟩
  | cons a l ih =>
    obtain ⟨z,hz,e⟩ := ih
    refine ⟨_, (eqNat p (Len.const a.val)).branch (h a) hz, fun x hx => ?_⟩
    by_cases H : f x = a
    · simp [H]
    · simp [show (f x).val ≠ a.val from fun he => H (Fin.ext he),e x (by simpa [H] using hx)]

theorem less (p : Len w n) (q : Len w m) : Bit w (fun x => decide (n x < m x)) := by
  refine (q.drop p).sign.change fun x => ?_
  simp only [rep,List.drop_replicate]
  cases h : m x - n x with
  | zero => simp [show ¬n x < m x by omega]
  | succ k => simp [List.replicate_succ, show n x < m x by omega]

theorem byPairs {k : ℕ} {f : A → Fin k} (p : Fast w (fun x => key (f x))) :
    Small w f := Small.fin p

def emitIf {Y : Type} (c : Y → Word) : Option Y → Word
  | none => []
  | some y => pairWords (c y) []

theorem givenFilterMap {X Y : A → Type} {l : ∀ x, Listing (X x)} {c : ∀ x, X x → Word}
    {d : ∀ x, Y x → Word} {f : ∀ x, X x → Option (Y x)}
    (h : Given w l c)
    (p : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Fast v (fun x => emitIf (d (j x)) (f (j x) (i x)))) :
    Rows w (fun x => (l x).data.filterMap (f x)) d := by
  have q := Rows.transform h (d:=fun x a => emitIf (d x) (f x a)) p
  refine (Rows.collect q).change fun x => ?_
  dsimp only
  induction (l x).data with
  | nil => rfl
  | cons a l ih =>
    cases h : f x a <;> simp only [List.flatMap_cons,List.filterMap_cons,h,ih] <;>
      simp [emitIf,pairWords,encodeList,List.append_assoc]

end
end VertexMachine.Board
