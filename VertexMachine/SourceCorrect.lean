import VertexMachine.SourceChart
open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.RealSystem
namespace VertexMachine.Source
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384
variable {A B : Type} {w : A → Word} {u : B → Word}
  {X Y : A → Type} {c : (x : A) → X x → Word} {d : (x : A) → Y x → Word}
  {l : (x : A) → List (X x)} {r : (x : A) → List (Y x)} {m n : A → ℕ}

open Circuit
open Board (sum)
variable {P Q : (x : A) → Plan (Fin (n x))}

open ETR
variable {t r : (x : A) → Term (Fin (n x))} {f g : (x : A) → Formula (Fin (n x))}
  {z : A → ℤ} {v : A → Word} {b : A → Bool}


theorem chartAr {n : ℕ} (t : Term (Fin n)) {s r : Word} {i k : ℕ}
    (h : s.drop i = Binary.term t ++ r) (e : weight t ≤ k) :
    (chart n s k i).1 = t := by
  induction t generalizing i k r with
  | var z =>
    cases k with
    | zero => simp [weight] at e
    | succ k =>
      apply Eq.trans _ (floorAr_ok h)
      change floorAr s (readAr (chart n s k) s i) = _
      simp only [readAr,h,Binary.term,List.cons_append,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_false,varVal_ok]
  | int z =>
    cases k with
    | zero => simp [weight] at e
    | succ k =>
      apply Eq.trans _ (floorAr_ok h)
      change floorAr s (readAr (chart n s k) s i) = _
      simp only [readAr,h,Binary.term,List.cons_append,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_true,ite_false,intVal_ok]
  | add a b ha hb =>
    simp only [weight] at e
    cases k with
    | zero => omega
    | succ k =>
      have u : s.drop (i+3) = Binary.term a ++ (Binary.term b ++ r) := by
        have z := drop_after (a:=[true,false,false]) (r:=(Binary.term a ++ Binary.term b) ++ r) h
        rw [List.append_assoc] at z
        exact z
      have x := ha (k:=k) u (by omega)
      have y := hb (k:=k) (drop_after u) (by omega)
      apply Eq.trans _ (floorAr_ok h)
      change floorAr s (readAr (chart n s k) s i) = _
      simp only [readAr,h,Binary.term,List.cons_append,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_true,ite_false,x,y]
  | sub a b ha hb =>
    simp only [weight] at e
    cases k with
    | zero => omega
    | succ k =>
      have u : s.drop (i+3) = Binary.term a ++ (Binary.term b ++ r) := by
        have z := drop_after (a:=[true,false,true]) (r:=(Binary.term a ++ Binary.term b) ++ r) h
        rw [List.append_assoc] at z
        exact z
      have x := ha (k:=k) u (by omega)
      have y := hb (k:=k) (drop_after u) (by omega)
      apply Eq.trans _ (floorAr_ok h)
      change floorAr s (readAr (chart n s k) s i) = _
      simp only [readAr,h,Binary.term,List.cons_append,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_true,ite_false,x,y]
  | mul a b ha hb =>
    simp only [weight] at e
    cases k with
    | zero => omega
    | succ k =>
      have u : s.drop (i+2) = Binary.term a ++ (Binary.term b ++ r) := by
        have z := drop_after (a:=[true,true]) (r:=(Binary.term a ++ Binary.term b) ++ r) h
        rw [List.append_assoc] at z
        exact z
      have x := ha (k:=k) u (by omega)
      have y := hb (k:=k) (drop_after u) (by omega)
      apply Eq.trans _ (floorAr_ok h)
      change floorAr s (readAr (chart n s k) s i) = _
      simp only [readAr,h,Binary.term,List.cons_append,List.headD_cons,List.tail_cons,
        ite_true,x,y]

theorem chartFo {n : ℕ} (f : Formula (Fin n)) {s r : Word} {i k : ℕ}
    (h : s.drop i = Binary.body f ++ r) (e : mass f ≤ k) :
    (chart n s k i).2 = f := by
  induction f generalizing i k r with
  | const z =>
    cases k with
    | zero => simp [mass] at e
    | succ k =>
      apply Eq.trans _ (floorFo_ok h)
      change floorFo s (readFo (chart n s k) s i) = _
      simp only [readFo,h,Binary.body,List.cons_append,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_false]
  | eq a b =>
    simp only [mass] at e
    cases k with
    | zero => omega
    | succ k =>
      have u : s.drop (i+3) = Binary.term a ++ (Binary.term b ++ r) := by
        have z := drop_after (a:=[false,true,false]) (r:=(Binary.term a ++ Binary.term b) ++ r) h
        rw [List.append_assoc] at z
        exact z
      have x := chartAr a (k:=k) u (by omega)
      have y := chartAr b (k:=k) (drop_after u) (by omega)
      apply Eq.trans _ (floorFo_ok h)
      change floorFo s (readFo (chart n s k) s i) = _
      simp only [readFo,h,Binary.body,List.cons_append,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_true,ite_false,x,y]
  | le a b =>
    simp only [mass] at e
    cases k with
    | zero => omega
    | succ k =>
      have u : s.drop (i+3) = Binary.term a ++ (Binary.term b ++ r) := by
        have z := drop_after (a:=[false,true,true]) (r:=(Binary.term a ++ Binary.term b) ++ r) h
        rw [List.append_assoc] at z
        exact z
      have x := chartAr a (k:=k) u (by omega)
      have y := chartAr b (k:=k) (drop_after u) (by omega)
      apply Eq.trans _ (floorFo_ok h)
      change floorFo s (readFo (chart n s k) s i) = _
      simp only [readFo,h,Binary.body,List.cons_append,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_true,ite_false,x,y]
  | lt a b =>
    simp only [mass] at e
    cases k with
    | zero => omega
    | succ k =>
      have u : s.drop (i+3) = Binary.term a ++ (Binary.term b ++ r) := by
        have z := drop_after (a:=[true,false,false]) (r:=(Binary.term a ++ Binary.term b) ++ r) h
        rw [List.append_assoc] at z
        exact z
      have x := chartAr a (k:=k) u (by omega)
      have y := chartAr b (k:=k) (drop_after u) (by omega)
      apply Eq.trans _ (floorFo_ok h)
      change floorFo s (readFo (chart n s k) s i) = _
      simp only [readFo,h,Binary.body,List.cons_append,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_true,ite_false,x,y]
  | and a b ha hb =>
    simp only [mass] at e
    cases k with
    | zero => omega
    | succ k =>
      have u : s.drop (i+3) = Binary.body a ++ (Binary.body b ++ r) := by
        have z := drop_after (a:=[true,false,true]) (r:=(Binary.body a ++ Binary.body b) ++ r) h
        rw [List.append_assoc] at z
        exact z
      have x := ha (k:=k) u (by omega)
      have y := hb (k:=k) (drop_after u) (by omega)
      apply Eq.trans _ (floorFo_ok h)
      change floorFo s (readFo (chart n s k) s i) = _
      simp only [readFo,h,Binary.body,List.cons_append,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_true,ite_false,x,y]
  | or a b ha hb =>
    simp only [mass] at e
    cases k with
    | zero => omega
    | succ k =>
      have u : s.drop (i+2) = Binary.body a ++ (Binary.body b ++ r) := by
        have z := drop_after (a:=[true,true]) (r:=(Binary.body a ++ Binary.body b) ++ r) h
        rw [List.append_assoc] at z
        exact z
      have x := ha (k:=k) u (by omega)
      have y := hb (k:=k) (drop_after u) (by omega)
      apply Eq.trans _ (floorFo_ok h)
      change floorFo s (readFo (chart n s k) s i) = _
      simp only [readFo,h,Binary.body,List.cons_append,List.headD_cons,List.tail_cons,
        ite_true,x,y]

end
end VertexMachine.Source
