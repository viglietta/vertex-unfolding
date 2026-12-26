import VertexDecision.UniversalWideTimeAll

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word} {n m : A → ℕ}
  {U K R : A → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (K i)] [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)]
  {a : ∀ i, Pins (U i) (K i) (R i)} {r : ∀ i, R i ≃ Fin (Fintype.card (R i))}
  {k : ∀ i, K i ≃ Fin (Fintype.card (K i))} {e : ∀ i, R i → Word}
  {pU : ∀ i, U i → Word} {pK : ∀ i, K i → Word}

theorem singleMatch {X : A → Type} {l : ∀ x, List (X x)} {c : ∀ x, X x → Word}
    {p : ∀ x, X x → Bool} {y : ∀ x, X x}
    (xs : Rows w l c)
    (ok : ∀ {B : Type} {v : B → Word} (j : B → A) (i : (x : B) → X (j x)),
      Fast v (fun x => w (j x)) → Fast v (fun x => c (j x) (i x)) →
      Bit v (fun x => p (j x) (i x)))
    (mem : ∀ x, y x ∈ l x) (eq : ∀ x z, p x z = true ↔ z = y x) :
    Fast w fun x => c x (y x) := by
  let out := fun x (v : Option (X x)) => v.elim [] (c x)
  refine (Print.findCode xs (p:=p) (out:=out) ok (Fast.const []) (fun _ _ _ u => u)).change
    fun x => ?_
  cases h : (l x).find? (p x) with
  | none => exact (List.find?_eq_none.mp h _ (mem x) ((eq _ _).mpr rfl)).elim
  | some z => exact congrArg (c x) ((eq _ _).mp (List.find?_some h))

theorem firstMatch {p : A → ℕ → Bool} (bound : Len w n)
    (ok : ∀ {B : Type} {v : B → Word} (j : B → A) (i : B → ℕ),
      Fast v (fun x => w (j x)) → Len v i → Bit v (fun x => p (j x) (i x)))
    (lim : ∀ x, m x < n x) (test : ∀ x, p x (m x) = true)
    (least : ∀ x i, p x i = true → m x ≤ i) : Len w m := by
  let y (x) : Fin (n x) := ⟨m x,lim x⟩
  let f (x) (i : Fin (n x)) :=
    p x i.val && !(List.finRange i.val).any (fun j => p x j.val)
  refine singleMatch (VertexMachine.enum bound) (p:=f) (y:=y) ?_ (fun _ => List.mem_finRange _) ?_
  · intro B v j i g h
    have l : Len v fun x => (i x).val := h
    have t := Rows.any (VertexMachine.enum l) (d:=fun x z => p (j x) z.val)
      (fun a b r k => ok (j ∘ a) (fun x => (b x).val) (g.via a r) k)
    exact VertexMachine.band (ok j _ g l) ((VertexMachine.Board.Small.bit t).post (fun b => [!b]))
  intro x z
  simp only [f,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,List.mem_finRange,
    forall_const]
  constructor
  · rintro ⟨u,h⟩
    apply Fin.ext
    refine le_antisymm (le_of_not_gt fun t => ?_) (least _ _ u)
    have s := h ⟨m x,t⟩
    exact s (test x)
  rintro rfl
  refine ⟨test x,?_⟩
  intro i
  exact fun g => (Nat.not_le.mpr i.isLt) (least _ _ g)

theorem halfLen (t : Len w n) : Len w fun x => n x / 2 := by
  apply firstMatch (p:=fun x i => decide (i+i = n x) || decide (i+i+1 = n x))
    (t.add (Len.const 1))
  · intro B v j i g h
    exact bor (eqNat (h.add h) (t.via j g)) (eqNat ((h.add h).add (Len.const 1)) (t.via j g))
  · intro x; omega
  · intro x; simp; omega
  intro x i a
  simp at a
  omega

theorem cornerLen {i : A → Fin 3} (t : Len w n) (s : Len w m)
    (v : Fast w fun x => VertexMachine.key (i x)) : Len w fun x => Short.x (n x) (m x) (i x) := by
  apply VertexMachine.Board.byPairs v (fun j x => rep (Short.x (n x) (m x) j))
  intro j
  have p := halfLen s
  fin_cases j
  · exact halfLen (s.add (Len.const 1))
  · have b := eqNat (p.add p) s
    refine (b.branch (p.add (Len.const 1))
      (VertexMachine.Source.len_sub (VertexMachine.Source.len_sub t (Len.const 2)) p)).change fun x => ?_
    simp only [Short.x,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  exact VertexMachine.Source.len_sub (VertexMachine.Source.len_sub t (Len.const 1)) p


end VertexDecision.Universal.WideTime
