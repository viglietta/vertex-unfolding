import VertexDecision.Seam

noncomputable section
namespace VertexDecision.Lock
open Flare
open VertexDecision.Slide (Axes)

namespace Plate

inductive Label
  | plain
  | exposed
  | single
  | double

def Label.bond : Label → Bool
  | .single | .double => true
  | _ => false

def Label.owns : Label → Bool
  | .double => true
  | _ => false

def Label.tip : Label → Bool
  | .exposed => true
  | _ => false

def lead (s : ℝ) (own : Bool) := if own then long s else untagged s

def rear (s : ℝ) : Label → List V2
  | .plain => [untagged s, short s]
  | .exposed => [untagged s, 0, short s]
  | .single => [untagged s, 0, shortBack s, short s]
  | .double => [long s, longBack s, 0, shortBack s, short s]

def bend (s : ℝ) (x y : V2) (t : ℝ) :=
  x + t • (y-x) - ((s^2/1000)^2*t*(1-t)) • perp (y-x)

def after (s : ℝ) (x y : V2) (tag : Bool) : List V2 :=
  if tag then [bend s x y (s^2/1000)] else []

def before (s : ℝ) (x y : V2) (tag : Bool) : List V2 :=
  if tag then [bend s x y (1-s^2/1000)] else []

def turn (p : V2) : V2 := (5/2-p.2,5/2+p.1)

def piece (s : ℝ) (a b : Label) : List V2 :=
  rear s a ++ after s (short s) (turn (lead s b.owns)) a.bond ++
    before s (short s) (turn (lead s b.owns)) b.owns

def ordinary (s : ℝ) (a b c d : Label) : List V2 :=
  piece s a b ++ (piece s b c).map turn ++ (piece s c d).map (turn ∘ turn) ++
    (piece s d a).map (turn ∘ turn ∘ turn)

def total (f : Label → Bool) (a b c d : Label) :=
  (f a).toNat + (f b).toNat + (f c).toNat + (f d).toNat

def Allowed (a b c d : Label) :=
  let n := total Label.bond a b c d
  let k := total Label.owns a b c d
  let e := total Label.tip a b c d
  n ≤ 3 ∧ (n = 3 → k = 0) ∧ e ≤ 1 ∧ (e = 1 → n = 1)

variable {s : ℝ} {a b c d : Label}

theorem piece_count (s : ℝ) (a b : Label) :
    (piece s a b).length =
    2 + 3*a.bond.toNat + a.owns.toNat + a.tip.toNat + b.owns.toNat := by
  cases a <;> cases b <;> rfl

theorem ordinary_count (s : ℝ) (a b c d : Label) :
    (ordinary s a b c d).length = 8 + 3*total Label.bond a b c d +
      2*total Label.owns a b c d + total Label.tip a b c d := by
  simp only [ordinary,List.length_append,List.length_map,piece_count,total]
  ring

theorem ordinary_bound (s : ℝ) (valid : Allowed a b c d) :
    (ordinary s a b c d).length ≤ 18 := by
  rw [ordinary_count]
  have le (x : Label) : x.owns.toNat ≤ x.bond.toNat := by cases x <;> decide
  have count : total Label.owns a b c d ≤ total Label.bond a b c d := by
    unfold total
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le a) (le b)) (le c)) (le d)
  unfold Allowed at valid
  dsimp only at valid
  omega

def corners (l : List V2) : Set V2 := {z | z ∈ l}

private theorem first (s : ℝ) (a b : Label) : lead s a.owns ∈ piece s a b := by
  cases a <;> simp [piece,rear,lead,Label.owns]

private theorem last (s : ℝ) (a b : Label) : short s ∈ piece s a b := by
  cases a <;> simp [piece,rear]

theorem ordinary_contains (s : ℝ) (a b c d : Label) (active : a.bond = true) :
    reference s (.ordinary b.owns) a.owns ⊆ corners (ordinary s a b c d) := by
  have front (z : V2) (hz : z ∈ rear s a) : z ∈ corners (ordinary s a b c d) := by
    simp [corners,ordinary,piece,hz]
  have right : rightEnd s (.ordinary b.owns) ∈ corners (ordinary s a b c d) := by
    have eq : turn (lead s b.owns) = rightEnd s (.ordinary b.owns) := by
      cases b <;> apply Prod.ext <;> simp [turn,Label.owns,lead,long,untagged,rightEnd] <;> ring
    have pt := List.mem_map.mpr ⟨_,first s b c,eq⟩
    simp only [corners,ordinary,Set.mem_ofPred_eq,List.mem_append]
    exact .inl (.inl (.inr pt))
  have left : leftEnd s (.ordinary b.owns) ∈ corners (ordinary s a b c d) := by
    have eq : (turn ∘ turn ∘ turn) (short s) = leftEnd s (.ordinary b.owns) := by
      apply Prod.ext <;> simp [turn,short,leftEnd] <;> ring
    simp only [corners,ordinary,Set.mem_ofPred_eq,List.mem_append]
    exact .inr (List.mem_map.mpr ⟨_,last s d a,eq⟩)
  intro z hz
  have sel : z ∈ rear s a ∨ z = rightEnd s (.ordinary b.owns) ∨ z = leftEnd s (.ordinary b.owns) := by
    cases a <;> simp [Label.bond] at active
    all_goals simp [reference,Label.owns,rear] at hz ⊢; tauto
  rcases sel with e|rfl|rfl
  · exact front _ e
  · exact right
  · exact left

inductive Front
  | test (rise skew : ℝ)
  | tether
  | jaw (upper forward : Bool)

def middle (s : ℝ) (p q : V2) (two : Bool) :=
  if two then [bend s p q (1/2)] else [bend s p q (1/3),bend s p q (2/3)]

def tip (s : ℝ) (p q r : V2) (tag : Bool) :=
  [p] ++ before s p q tag ++ [q] ++ after s q r tag ++ [r]

def front (s : ℝ) : Front → List V2
  | .test h m =>
    let p : V2 := (1/4,5/2*(3+h+m/10))
    let q : V2 := (-1/4,5/2*(3+h-m/10))
    middle s (rightEnd s .station) p false ++ [p,q] ++ middle s q (leftEnd s .station) false
  | .tether =>
    let y := 5/2*(3-s^2)
    let p : V2 := (5/4,y-5*s/4)
    let q : V2 := (-5/4,y-5*s/4)
    middle s (rightEnd s .station) p false ++ tip s p (0,y) q true ++
      middle s q (leftEnd s .station) false
  | .jaw upper forward =>
    let a : V2 := (if forward then 5 else -5,5)
    let b : V2 := (0,15/2)
    let x : ℝ := if upper then 5/4 else 5/2
    let c : V2 := (if forward then -x else x, if upper then 5 else 5/2*(3-1/10^7))
    let p := if forward then a else c
    let q := if forward then c else a
    middle s (rightEnd s .station) p (forward || upper) ++
      tip s p b q (forward && !upper) ++ middle s q (leftEnd s .station) (!forward || upper)

def attached (own : Bool) : Label := if own then .double else .single

def station (s : ℝ) (own : Bool) (f : Front) : List V2 :=
  [leftEnd s .station] ++ before s (leftEnd s .station) (lead s own) own ++
    rear s (attached own) ++ after s (short s) (rightEnd s .station) true ++
    [rightEnd s .station] ++ front s f

theorem station_bound (s : ℝ) (own : Bool) (f : Front) : (station s own f).length ≤ 18 := by
  have bound : (front s f).length ≤ 9 := by
    cases f with
    | test h m => simp [front,middle]
    | tether => simp [front,middle,tip,after,before]
    | jaw up forward => cases up <;> cases forward <;> simp [front,middle,tip,after,before]
  cases own <;> simp [station,before,after,rear,attached] <;> omega

theorem station_contains (s : ℝ) (own : Bool) (f : Front) :
    reference s .station own ⊆ corners (station s own f) := by
  intro z hz
  cases own <;> simp [reference,corners,station,rear,attached] at hz ⊢ <;> tauto

inductive Pattern (own : Bool)
  | tile (b c d : Label) (valid : Allowed (attached own) b c d)
  | special (f : Front)

variable {own : Bool}

def vertices (s : ℝ) : Pattern own → List V2
  | .tile b c d _ => ordinary s (attached own) b c d
  | .special f => station s own f

def profile : Pattern own → End
  | .tile b _ _ _ => .ordinary b.owns
  | .special _ => .station

theorem bound (s : ℝ) (w : Pattern own) : (vertices s w).length ≤ 18 := by
  cases w with
  | tile b c d valid => exact ordinary_bound s valid
  | special f => exact (station_bound s own f).trans (by decide)

def face (s : ℝ) (w : Pattern own) := corners (vertices s w)

theorem contains (s : ℝ) (w : Pattern own) :
    reference s (profile w) own ⊆ face s w := by
  cases w with
  | tile b c d valid =>
    have eq : (attached own).owns = own := by cases own <;> rfl
    have active : (attached own).bond = true := by cases own <;> rfl
    have sub := ordinary_contains s (attached own) b c d active
    rw [eq] at sub
    exact sub
  | special f => exact station_contains s own f

theorem locked {K L M : Set V2} {f g : V2 → V2} (a : Pattern true) (b : Pattern false)
    (pos : 0 < s) (sm : s ≤ 1/10000)
    (ra : Rigid (face s a) f) (rb : Rigid (face s b) g) (pivot : g 0 = f 0)
    (hk : TagCopy s ((s^2/1000)^2) (f (short s)) K)
    (hl : TagCopy s ((s^2/1000)^2) (g (short s)) L)
    (hm : TagCopy s ((s^2/1000)^2) (f (long s)) M)
    (ba : Apart (g '' face s b) (f '' face s a)) (ak : Apart (f '' face s a) K)
    (bl : Apart (g '' face s b) L) (am : Apart (f '' face s a) M)
    (kb : Apart K (g '' face s b)) (la : Apart L (f '' face s a))
    (mb : Apart M (g '' face s b)) (kl : Apart K L) :
    (vertices s a).length ≤ 18 ∧ (vertices s b).length ≤ 18 ∧
      ∃ u v, Axes u v ∧ (∀ x ∈ face s a, f x = f 0 + place u v x) ∧
        (∀ y ∈ face s b, g y = f 0 - place u v y) :=
  ⟨bound s a,bound s b,forced_bond pos sm (contains s a) (contains s b)
    ra rb pivot hk hl hm ba ak bl am kb la mb kl⟩

end Plate
end VertexDecision.Lock
