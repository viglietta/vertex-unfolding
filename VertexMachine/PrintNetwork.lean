import VertexMachine.PrintChoice
import VertexMachine.PrintCodes
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small)
open Param (constant)
open DiskMap
namespace Print
variable {A B : Type} {w : A → Word} {u : B → Word}

open Cap Cap.Links
variable {D E : A → Type} {N : (x : A) → Alg.Network (D x) (E x)}
  {d : (x : A) → D x → Word} {e : (x : A) → E x → Word}

structure Net (w : A → Word) {D E : A → Type} (N : (x : A) → Alg.Network (D x) (E x))
    (d : (x : A) → D x → Word) (e : (x : A) → E x → Word) : Prop where
  dinj : ∀ x, Function.Injective (d x)
  einj : ∀ x, Function.Injective (e x)
  nodes : Rows w (fun x => (N x).nodes) d
  edges : Rows w (fun x => (N x).edges) e
  split : Fast w (fun x => e x (N x).s)
  lhs : ∀ {B : Type} {u : B → Word} (j : B → A) (i : (y : B) → E (j y)),
    Fast u (fun y => w (j y)) → Fast u (fun y => e (j y) (i y)) →
    Fast u (fun y => d (j y) ((N (j y)).G.left (i y)))
  rhs : ∀ {B : Type} {u : B → Word} (j : B → A) (i : (y : B) → E (j y)),
    Fast u (fun y => w (j y)) → Fast u (fun y => e (j y) (i y)) →
    Fast u (fun y => d (j y) ((N (j y)).G.right (i y)))

namespace Net

theorem via (g : Net w N d e) (j : B → A) (p : Fast u fun y => w (j y)) :
    Net u (fun y => N (j y)) (fun y => d (j y)) (fun y => e (j y)) :=
  ⟨fun _ => g.dinj _,fun _ => g.einj _,Rows.via g.nodes j p,Rows.via g.edges j p,g.split.via j p,
    fun k i h => g.lhs (fun y => j (k y)) i (p.via k h),
    fun k i h => g.rhs (fun y => j (k y)) i (p.via k h)⟩

theorem ends (g : Net w N d e) :
    Rows w (fun x => (N x).ends) (fun x => prod (e x) bit) := by
  apply Source.bind g.edges
  intro B u j i s t
  exact (t.pair (Fast.const [false])).pair ((t.pair (Fast.const [true])).pair (Fast.const []))

variable {v : (x : A) → End (E x)}

theorem atEnd (g : Net w N d e) (h : Fast w fun x => prod (e x) bit (v x)) :
    Fast w fun x => d x ((N x).atEnd (v x)) := by
  unfold prod bit at h
  have z : Bit w (fun x => (v x).2) := right h
  refine (z.branch (g.rhs id (fun x => (v x).1) (Fast.self _) (left h))
    (g.lhs id (fun x => (v x).1) (Fast.self _) (left h))).change fun x => ?_
  unfold Alg.Network.atEnd
  simp only [id_eq]
  split <;> rfl

theorem across (g : Net w N d e) (h : Fast w fun x => prod (e x) bit (v x)) :
    Fast w fun x => d x (if (v x).2 then (N x).G.left (v x).1 else (N x).G.right (v x).1) := by
  unfold prod bit at h
  have z : Bit w (fun x => (v x).2) := right h
  refine (z.branch (g.lhs id (fun x => (v x).1) (Fast.self _) (left h))
    (g.rhs id (fun x => (v x).1) (Fast.self _) (left h))).change fun x => ?_
  simp only [id_eq]
  split <;> rfl

variable [∀ x, DecidableEq (D x)] [∀ x, DecidableEq (E x)]

theorem enlarge (g : Net w N d e) {l : (x : A) → List (D x)} {a : ∀ x, E x}
    (p : Fast w fun x => e x (a x)) (h : Rows w l d) :
    Rows w (fun x => (N x).enlarge (a x) (l x)) d := by
  apply Rows.filter g.nodes
  intro B t j i s q
  apply bor (Rows.member (Rows.via h j s) (fun _ => g.dinj _) i q)
  apply Rows.any (Rows.via g.ends j s)
  intro C u k v r z
  let f (y : C) := j (k y)
  have step := s.via k r
  have h' := Rows.via h f step
  have g' := g.via f step
  have aa := bneg ((left (show Fast u fun y => pairWords (e (f y) (v y).1) [(v y).2] from z)).eq
    (p.via f step))
  have bb := Rows.member h' g'.dinj (fun y => (N (f y)).atEnd (v y)) (g'.atEnd z)
  have cc := (g'.across z).eq (q.via k r)
  refine (band aa (band bb cc)).change fun x => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [(g.einj _).eq_iff,(g.dinj _).eq_iff,f,ne_eq]

theorem zone (g : Net w N d e) (h : Fast w fun x => prod (e x) bit (v x)) :
    Rows w (fun x => (N x).zone (v x)) d := by
  let val (x : A) (k : ℕ) := encodeList (((N x).flood (v x) k).map (d x))
  refine iterateBounded (value:=val) (Rows.size g.nodes) g.nodes
    ((g.atEnd h).pair (Fast.const [])) ?_ ?_
  · intro x i
    unfold val
    rw [Alg.Network.flood]
    exact filter_budget _ _ _
  · intro B u j k s q
    have a : Fast u fun y => e (j y) (v (j y)).1 := by
      unfold prod at h
      exact (left h).via j s
    exact (g.via j s).enlarge (a:=fun y => (v (j y)).1)
      (l:=fun y => (N (j y)).flood (v (j y)) (k y)) a q

theorem inner (g : Net w N d e) (h : Fast w fun x => prod (e x) bit (v x)) :
    Bit w (fun x => (N x).inner (v x)) := by
  have zone := g.zone h
  have a := Rows.member zone g.dinj (fun x => (N x).G.left (N x).s)
    (g.lhs id _ (Fast.self _) g.split)
  have b := Rows.member zone g.dinj (fun x => (N x).G.right (N x).s)
    (g.rhs id _ (Fast.self _) g.split)
  have eq (k : Bool) := (g.split.pair (Fast.const [k])).eq h
  refine (band (bor (bneg a) (eq false)) (bor (bneg b) (eq true))).change fun x => ?_
  have inj := Source.prod_inj (g.einj x) bitInj
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Alg.Network.inner,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,← imp_iff_not_or]
  have equal (k : Bool) : pairWords (e x (N x).s) [k] = prod (e x) bit (v x) ↔
      ((N x).s,k) = v x := by
    change prod (e x) bit ((N x).s,k) = prod (e x) bit (v x) ↔ _
    exact inj.eq_iff
  simp only [equal]

theorem depth (g : Net w N d e) {i : ∀ x, D x}
    (h : Fast w (fun x => d x (i x))) : Len w fun x => (N x).depth (i x) := by
  let out (x : A) (u : Option (End (E x))) := rep (match u with
    | none => 1
    | some v => ((N x).zone v).length)
  let ok (x : A) (u : End (E x)) := decide ((N x).atEnd u = i x) && (N x).inner u
  have a := findCode g.ends (out:=out) (p:=ok)
  have b : Fast w (fun x => out x ((N x).ends.find? (ok x))) := by
    refine a ?_ (Len.const 1) (fun j v s t => Rows.size ((g.via j s).zone t))
    intro B u j v s t
    apply band _ ((g.via j s).inner t)
    exact (((g.via j s).atEnd t).eq (h.via j s)).change fun _ => by simp [(g.dinj _).eq_iff]
  refine b.change fun x => ?_
  dsimp only
  unfold out Alg.Network.depth ok
  split <;> split <;> grind

end Net
end Print

end
end VertexMachine
