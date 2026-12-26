import VertexDecision.Gauges

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ} {z : Slot} {b : Bool}

def bTap (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) (l : Bool) : Tap Q :=
  ⟨⟨z,0,l⟩,.bar b,use,e⟩

def bankNo (l : Bool) : Bank → Head .bar l
  | .inl f => ⟨if f then 17 else 18,by cases l <;> cases f <;> decide⟩
  | .inr i => ⟨i.val,by cases l <;> simp [size]; all_goals omega⟩

def composite (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) (l : Bool)
    (i : Head .bar l) : Main Q := .inr ⟨bTap use e l,.inr i⟩

def barNo (w : Bool) : Head .bar true := ⟨if w then 19 else 20,by cases w <;> decide⟩

def bFace (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) : BarIndex → Main Q
  | .inl w => composite use e true (barNo w)
  | .inr (.inl i) => composite use e true (bankNo true i)
  | .inr (.inr i) => composite use e false (bankNo false i)

def serialB : BarIndex → Bool × ℕ
  | .inl w => (true,(barNo w).val)
  | .inr (.inl i) => (true,(bankNo true i).val)
  | .inr (.inr i) => (false,(bankNo false i).val)

theorem serialB_inj : Function.Injective serialB := by
  rintro (b|(v|i)|v|i) (c|(w|j)|w|j) e <;> simp [serialB,barNo,bankNo,Fin.ext_iff] at e ⊢
  all_goals first | exact e | omega | split_ifs at e <;> (try simp_all) <;> omega

theorem bFace_inj (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) :
    Function.Injective (bFace use e) := by
  let no (t : Twigs Q) := (t.1.left,Sum.elim (fun _ => 0) Fin.val t.2)
  let f : Main Q → Bool × ℕ := Sum.elim (fun _ => (false,0)) no
  have h (i : BarIndex) : f (bFace use e i) = serialB i := by rcases i with u|j|j <;> rfl
  intro i j p
  exact serialB_inj ((h i).symm.trans ((congrArg f p).trans (h j)))

def baseB (z : Slot) (l : Bool) : V2 := focus z 0 + (0,if l then -50 else 50)

def bankAt (z : Slot) (l : Bool) (i : Bank) :=
  Post.offset (firstPort z 0).base (bankPost l (bankNo l i).val)

theorem seat_even (i : Seat) : (2:ℝ)*(↑(xc i / 2):ℝ) = ↑(xc i) ∧
    (2:ℝ)*(↑(yc i / 2):ℝ) = ↑(yc i) := by
  exact_mod_cast (show 2*(xc i/2) = xc i ∧ 2*(yc i/2) = yc i by fin_cases i <;> decide)

theorem seat_map (z : Slot) (l : Bool) (i : Seat) :
    (bankAt z l (.inr i)).placeAt = keyMap (seat (baseB z l) (!l) i) E N := by
  have a : center (bankAt z l (.inr i)).pt = seat (baseB z l) (!l) i := by
    cases l <;> apply Prod.ext <;>
      simp [center,bankAt,Post.offset,firstPort,Port.base,bankPost,bankNo,i.isLt,baseB,seat,focus]
    all_goals linarith [(seat_even i).1,(seat_even i).2]
  have k : (bankAt z l (.inr i)).up = .top := by simp [bankAt,Post.offset,bankPost,bankNo,i.isLt]
  rw [Post.placeAt,a,k]
  rfl

theorem jaw_map (z : Slot) (l w : Bool) :
    (bankAt z l (.inl w)).placeAt = jawPose (baseB z l) w := by
  funext x
  cases l <;> cases w <;> apply Prod.ext <;>
    simp [bankAt,Post.offset,bankPost,bankNo,firstPort,Port.base,baseB,focus,Post.placeAt,
      keyMap,jawPose,stand,world,place,center,hand,Pole.unit,east,E,N] <;> ring

theorem bank_fixed (l : Bool) (i : Bank) :
    fixed (r := .bar) (l := l) (.inr (bankNo l i)) := by
  rcases i with w|j
  · cases l <;> cases w <;> rfl
  · cases l <;> fin_cases j <;> rfl

theorem bank_profile (h m : ℝ) (b l : Bool) (i : Bank) : Head.desc h m b (bankNo l i) =
    match i with
    | .inl w => .station true (.jaw (!l) w)
    | .inr j => .tile (southC (!l) j) (eastC j) (northC (!l) j) (westC j) := by
  rcases i with w|j
  · cases l <;> cases w <;> rfl
  · cases l <;> fin_cases j <;> rfl

theorem seat_move (s : ℝ) (d v : V2) (l : Bool) (i : Bank) :
    offsetBy v (bank s d l i) = bank s (d+v) l i := by
  cases i <;> simp only [bank,jaw,cradle,tile,offsetBy,Set.image_image] <;>
    congr 1 <;> funext x <;> apply Prod.ext <;>
    simp [jawPose,stand,keyMap,world,seat] <;> ring

end VertexDecision.Trace.Build
