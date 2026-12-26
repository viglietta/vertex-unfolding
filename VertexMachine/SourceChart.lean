import VertexMachine.SourceLeaves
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


abbrev Cell (n : ℕ) := Term (Fin n) × Formula (Fin n)
abbrev Chart (n : ℕ) := ℕ → Cell n

def readAr {n : ℕ} (q : Chart n) (s : Word) (i : ℕ) : Term (Fin n) :=
  let v := s.drop i
  if v.headD false then
    if v.tail.headD false then
      let a := (q (i+2)).1
      .mul a (q (i+2+(Binary.term a).length)).1
    else
      let a := (q (i+3)).1
      let b := (q (i+3+(Binary.term a).length)).1
      if v.tail.tail.headD false then .sub a b else .add a b
  else if v.tail.headD false then .int (intVal v.tail.tail)
  else safeVar n (min (raw v.tail.tail).1 n)

def readFo {n : ℕ} (q : Chart n) (s : Word) (i : ℕ) : Formula (Fin n) :=
  let v := s.drop i
  let a := (q (i+3)).1
  let b := (q (i+3+(Binary.term a).length)).1
  if v.headD false then
    if v.tail.headD false then
      let x := (q (i+2)).2
      .or x (q (i+2+(Binary.body x).length)).2
    else if v.tail.tail.headD false then
      let x := (q (i+3)).2
      .and x (q (i+3+(Binary.body x).length)).2
    else .lt a b
  else if v.tail.headD false then
    if v.tail.tail.headD false then .le a b else .eq a b
  else .const (v.tail.tail.headD false)

def floorAr {n : ℕ} (s : Word) (t : Term (Fin n)) :=
  if decide ((Binary.term t).length ≤ s.length) then t else .int 0

def floorFo {n : ℕ} (s : Word) (f : Formula (Fin n)) :=
  if decide ((Binary.body f).length ≤ s.length) then f else .const false

def update {n : ℕ} (q : Chart n) (s : Word) (i : ℕ) : Cell n :=
  (floorAr s (readAr q s i),floorFo s (readFo q s i))

def chart (n : ℕ) (s : Word) : ℕ → Chart n
  | 0 => fun _ => (.int 0,.const false)
  | k+1 => update (chart n s k) s

theorem chart_cap (n : ℕ) (s : Word) (k i : ℕ) :
    chart n s k (min i s.length) = chart n s k i := by
  by_cases e : i ≤ s.length
  · rw [min_eq_left e]
  rw [min_eq_right (by omega : s.length ≤ i)]
  cases k with
  | zero => rfl
  | succ k =>
    simp [chart,update,readAr,readFo,List.drop_eq_nil_of_le (by omega : s.length ≤ i)]

theorem drop_after {s a r : Word} {i : ℕ} (h : s.drop i = a ++ r) :
    s.drop (i+a.length) = r := by
  rw [← List.drop_drop,h,List.drop_left]

theorem floorAr_ok {n : ℕ} {s r : Word} {i : ℕ} {t : Term (Fin n)}
    (h : s.drop i = Binary.term t ++ r) : floorAr s t = t := by
  have e := congrArg List.length h
  rw [List.length_drop,List.length_append] at e
  simp [floorAr,show (Binary.term t).length ≤ s.length by omega]

theorem floorFo_ok {n : ℕ} {s r : Word} {i : ℕ} {f : Formula (Fin n)}
    (h : s.drop i = Binary.body f ++ r) : floorFo s f = f := by
  have e := congrArg List.length h
  rw [List.length_drop,List.length_append] at e
  simp [floorFo,show (Binary.body f).length ≤ s.length by omega]


end
end VertexMachine.Source
