import VertexMachine.PrintTable
import VertexMachine.BoardFinite
import VertexMachine.Iteration
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open SectionF.RegisteredListFold (foldWord foldWord_spec foldWord_polyTime)
open Board (sum prod Small)
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)}

theorem Rows.map {f : ∀ x, X x → Y x} (h : Rows w l c)
    (s : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Fast v (fun x => d (j x) (f (j x) (i x)))) :
    Rows w (fun x => (l x).map (f x)) d := by
  have a := Rows.transform h (d:=fun x i => d x (f x i)) s
  exact a.change fun _ => by rw [List.map_map]; rfl

theorem Rows.member [∀ x, DecidableEq (X x)] (p : Rows w l c)
    (inj : ∀ x, Function.Injective (c x)) (i : (x : A) → X x)
    (v : Fast w (fun x => c x (i x))) :
    Bit w (fun x => decide (i x ∈ l x)) := by
  have a := Rows.any p (d:=fun x y => decide (c x (i x) = c x y))
    (fun j _ e h => (v.via j e).eq h)
  refine a.change fun x => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,(inj _).eq_iff]

private def revStep (x : Word) := pairWords (secondWord x) (firstWord x)

theorem Rows.rev (h : Rows w l c) : Rows w (fun x => (l x).reverse) c := by
  have p : PolyTime revStep := Bridge.GateInit.pair_poly secondWord_polyTime firstWord_polyTime
  have t := foldWord_polyTime revStep p 2 1 (fun a b => by
    rw [revStep,firstWord_pair,secondWord_pair,SectionF.RegisteredListFold.pairWords_length]; omega)
  refine (((Fast.const []).pair h).call t).change fun x => ?_
  have spec (xs ys : List Word) :
      xs.foldl (fun a b => revStep (pairWords a b)) (encodeList ys) =
      encodeList (xs.reverse ++ ys) := by
    induction xs generalizing ys with
    | nil => simp
    | cons z zs ih =>
      rw [List.foldl_cons,revStep,firstWord_pair,secondWord_pair]
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (z::ys)
  rw [foldWord_spec,List.map_reverse]
  exact (spec _ []).trans (by rw [List.append_nil])

theorem Rows.dedup [∀ x, DecidableEq (X x)] (h : Rows w l c)
    (inj : ∀ x, Function.Injective (c x)) : Rows w (fun x => (l x).dedup) c := by
  let inp (p : List Word × Word) := pairWords (encodeList (p.1.map id)) p.2
  have ys : Rows inp Prod.fst (fun _ => id) := left (Fast.self inp)
  obtain ⟨test,t,ok⟩ := Rows.member ys (fun _ => Function.injective_id) Prod.snd (right (Fast.self inp))
  let put (z : Word) := if (test z).headD false then firstWord z else revStep z
  have p : PolyTime put := Fast.done (((Fast.self _).call t).sign.branch
    ((Fast.self _).call firstWord_polyTime) ((Fast.self _).call
      (show PolyTime revStep from Bridge.GateInit.pair_poly secondWord_polyTime firstWord_polyTime)))
  have b := foldWord_polyTime put p 2 1 (fun a b => by
    unfold put
    split
    · rw [firstWord_pair]; omega
    · rw [revStep,firstWord_pair,secondWord_pair,SectionF.RegisteredListFold.pairWords_length]; omega)
  refine (((Fast.const []).pair (Rows.rev h)).call b).change fun x => ?_
  rw [foldWord_spec]
  dsimp only
  induction l x with
  | nil => rfl
  | cons a xs ih =>
    have q := ok (xs.dedup.map (c x),c x a)
    simp only [inp,List.map_id] at q
    rw [List.reverse_cons,List.map_append,List.foldl_append,List.map_singleton,List.foldl_cons,
      List.foldl_nil,ih]
    unfold put
    rw [q,List.headD_cons,revStep,secondWord_pair,firstWord_pair]
    by_cases e : a ∈ xs
    · have y := List.mem_map_of_mem (f:=c x) (List.mem_dedup.mpr e)
      rw [List.dedup_cons_of_mem e]
      apply ite_eq_left
      simpa using y
    · have y : c x a ∉ xs.dedup.map (c x) := by simp [(inj _).eq_iff,e]
      rw [List.dedup_cons_of_notMem e,ite_eq_right (by simpa using y)]
      rfl

theorem bySum {i : ∀ x, X x ⊕ Y x} {f : ∀ x, X x ⊕ Y x → Word}
    (h : Fast w (fun x => sum (c x) (d x) (i x)))
    (a : ∀ {B : Type} {u : B → Word} (j : B → A) (v : ∀ b, X (j b)),
      Fast u (fun b => w (j b)) → Fast u (fun b => c (j b) (v b)) →
      Fast u (fun b => f (j b) (.inl (v b))))
    (b : ∀ {B : Type} {u : B → Word} (j : B → A) (v : ∀ b, Y (j b)),
      Fast u (fun b => w (j b)) → Fast u (fun b => d (j b) (v b)) →
      Fast u (fun b => f (j b) (.inr (v b)))) : Fast w fun x => f x (i x) := by
  let l (z : Σ x, X x) := pairWords (w z.1) (c z.1 z.2)
  let r (z : Σ x, Y x) := pairWords (w z.1) (d z.1 z.2)
  obtain ⟨_,m,e⟩ := a (u:=l) Sigma.fst Sigma.snd (left (Fast.self l)) (right (Fast.self l))
  obtain ⟨_,n,t⟩ := b (u:=r) Sigma.fst Sigma.snd (left (Fast.self r)) (right (Fast.self r))
  have p := (Fast.self w).pair h.tail
  refine (h.sign.branch (p.call n) (p.call m)).change fun x => ?_
  cases i x with
  | inl y => exact e ⟨x,y⟩
  | inr y => exact t ⟨x,y⟩

theorem fieldSmall {D : Type} [Fintype D] {f : A → D}
    (p : Fast w (fun x => Source.field (f x))) : Small w f :=
  ((Board.byPairs (f:=fun x => Fintype.equivFin D (f x)) p).map (Fintype.equivFin D).symm).change
    fun _ => (Fintype.equivFin D).symm_apply_apply _

end
end VertexMachine
