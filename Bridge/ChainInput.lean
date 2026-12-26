import Bridge.Sequence
import Bridge.ChainGrid

namespace Bridge.Chain
open SingleCut Plan Padded ConvexUnfolding.SectionC
open SourceReferenceGradients DyadicBounds SourcePlacement
open Lean.Grind
noncomputable section
variable {ι : Type} (d : Problem ι)

def onColumn : Point d → Bool
  | .Y _ => false
  | _ => true

def halfUnits (x : Point d) : Nat := 2*w d x +
  match x with
  | .P _ | .Q _ => 1
  | _ => 0

def column := (Sequence.order d).filter (onColumn d)

theorem size : (column d).length ≤ count d := by
  rw [← Sequence.length]
  exact List.length_filter_le _ _

private theorem permSum {xs ys : List Nat} (e : xs.Perm ys) : xs.sum = ys.sum := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ab bc => exact ab.trans bc

def amount (l : List (Point d)) := ((l.filter (onColumn d)).map (halfUnits d)).sum

private theorem preserved (l : List (Point d)) (ok : ∀ v ∈ l,
    (∃ i, v = .spacer i) ∨ (∃ j, v = .ordinary j)) :
    amount d l = 2*(l.map (w d)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have tail := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    rcases ok v (by simp) with ⟨_,rfl⟩|⟨_,rfl⟩
    all_goals
      unfold amount at *
      simp only [List.filter_cons,onColumn,ite_true,List.map_cons,List.sum_cons,halfUnits]
      omega

private theorem pairs (l : List (ι × Bool)) :
    let row : List (Point d) := l.map Vertex.P ++ l.map Vertex.Q ++ l.map Vertex.Y
    amount d row = 2*(row.map (w d)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have hy : w d (.Y v) = 1 := rfl
    simp only [amount,List.map_cons,List.filter_append,List.filter_cons,onColumn,
      ite_true,Bool.false_eq_true,ite_false,List.map_append,List.sum_append,List.sum_cons,
      halfUnits] at ih ⊢
    omega

private theorem sections {p s q u v t : Nat} (a b : Nat)
    (hp : p = 2*q) (hs : s = 2*u) (he : a+b = 2*(v+t)) :
    p+(a+s)+b = 2*(q+(v+u)+t) := by omega

private theorem middle_mass : amount d (rest d) = 2*M d := by
    rw [← Padded.middle]
    let pair : List (Point d) := d.labels.map Vertex.P ++ d.labels.map Vertex.Q
    let extra : List (Point d) := d.labels.map Vertex.Y
    let simple : List (Point d) := (Slots.items d.cnf).map Vertex.ordinary
    have hp : amount d (pads d) = 2*((pads d).map (w d)).sum := by
      apply preserved
      intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact .inl ⟨i,rfl⟩
    have hs : amount d simple = 2*(simple.map (w d)).sum := by
      apply preserved
      intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact .inr ⟨i,rfl⟩
    have he : amount d (pair ++ extra) = 2*((pair ++ extra).map (w d)).sum := pairs d d.labels
    change amount d (pads d ++ (pair ++ simple) ++ extra) =
      2*((pads d ++ (pair ++ simple) ++ extra).map (w d)).sum
    simp only [amount,List.filter_append,List.map_append,List.sum_append] at hp hs he ⊢
    exact sections _ _ hp hs he

private theorem put_back (a b m u t : Nat) (eq : a + m + b = 3*t) (mass : u = 2*m) :
    2*a + 0 + (2*b + 0 + u) = 6*t := by omega

private theorem rearrange {X : Type} (f : X → Bool) (g : X → Nat)
    {xs ys : List X} (e : xs.Perm ys) :
    ((xs.filter f).map g).sum = ((ys.filter f).map g).sum :=
  permSum ((e.filter f).map g)

private theorem fCost (a b : Nat) : cost d a b .first = a := rfl
private theorem lCost (a b : Nat) : cost d a b .last = b := rfl

private theorem ends {X : Type} (f : X → Bool) (g : X → Nat)
    (v u : X) (xs : List X) (p : f v = true) (q : f u = true) :
    (((v::u::xs).filter f).map g).sum = g v + (g u + ((xs.filter f).map g).sum) := by
  simp only [List.filter_cons,p,q,ite_true,List.map_cons,List.sum_cons]

private theorem heads (a b : Nat) (weight : Point d → Nat)
    (f : weight .first = a) (l : weight .last = b) (tail : Nat) :
    2*weight .first + 0 + (2*weight .last + 0 + tail) = 2*a + 0 + (2*b + 0 + tail) := by
  rw [f,l]

theorem distributed : ((column d).map (halfUnits d)).sum = 6*T d := by
  unfold column
  refine (rearrange (onColumn d) (halfUnits d) (Sequence.order_perm d)).trans ?_
  refine (ends (onColumn d) (halfUnits d) .first .last (rest d) rfl rfl).trans ?_
  refine (heads d (first d) (last d) (w d) (fCost d _ _) (lCost d _ _) (amount d (rest d))).trans ?_
  exact put_back (first d) (last d) (M d) (amount d (rest d)) (T d)
    (LoadScale.ends (M d) (A d) (h d)).2.2 (middle_mass d)

theorem at_least_one (x : Point d) (hx : x ∈ column d) : 2 ≤ halfUnits d x := by
  have h := (Sequence.order_perm d).mem_iff.mp (List.mem_filter.mp hx).1
  have positive : 0 < w d x := by
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_trans (B_pos d) (heavy d).1
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_trans (B_pos d) (heavy d).2
    exact (rest_cost d x h).2.1
  unfold halfUnits
  omega

def unit := radius 600 / (T d : Rat)
def targetMass (x : Point d) := (halfUnits d x : Rat) * unit d / 2

theorem unit_pos : 0 < unit d :=
  Rat.mul_pos (radius_pos 600) (Rat.inv_pos.mpr
    (Rat.natCast_pos.mpr (show 0 < T d from LoadScale.positive (M d) (A d) (h d))))

theorem minimum (x : Point d) (hx : x ∈ column d) : unit d ≤ targetMass d x := by
  have lo := Rat.natCast_le_natCast.mpr (at_least_one d x hx)
  rw [Rat.natCast_ofNat] at lo
  have := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt (unit_pos d))
  unfold targetMass
  grind

theorem total : ((column d).map (targetMass d)).sum = 3*radius 600 := by
  have gen (xs : List (Point d)) : (xs.map (targetMass d)).sum =
      ((xs.map (halfUnits d)).sum : Rat)*unit d / 2 := by
    induction xs with
    | nil => simp; grind
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Rat.natCast_add]
      unfold targetMass
      grind
  rw [gen,distributed,Rat.natCast_mul,Rat.natCast_ofNat]
  have tp : 0 < (T d : Rat) := Rat.natCast_pos.mpr (LoadScale.positive (M d) (A d) (h d))
  have ident : unit d * (T d : Rat) = radius 600 := Rat.div_mul_cancel (Rat.ne_of_gt tp)
  grind

def provisional (p : Nat) := grid p centerY ((column d).map (targetMass d))

def samples (p : Nat) (z : Rat) := draw p z (rootY,0) (provisional d p)

theorem budget {p : Nat} (two : 2 ≤ d.labels.length) (prec : 1000 + 2*count d ≤ p) :
    YOrder (rootY,0) (provisional d p) ∧
    (∀ x ∈ provisional d p, 6*radius p < x.1*x.2) ∧ moment (provisional d p) ≤ 2 := by
  have top : T d ≤ 2^(2*count d) := by
    rw [Nat.pow_mul]; exact Nat.le_of_lt (Padded.target d two)
  have size' : ((column d).map (targetMass d)).length ≤ 2^(2*count d) := by
    rw [List.length_map]
    exact Nat.le_trans (size d) (Nat.le_trans (by omega : count d ≤ 2*count d)
      (Nat.le_of_lt Nat.lt_two_pow_self))
  apply checked (T := T d) (LoadScale.positive (M d) (A d) (h d)) prec top _ size' _ (total d)
  intro k mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact minimum d x hx

open SourceReferenceCurvature

theorem concrete {p : Nat} {z : Rat} (two : 2 ≤ d.labels.length)
    (prec : 1000 + 2*count d ≤ p) (hz : 0 < z) :
    YOrder (rootY,0) (samples d p z) ∧ PositiveCurvatures (rootY,0) (samples d p z) ∧
    Separated (firstGradient (rootY,0) (samples d p z)) (tailGradients (rootY,0) (samples d p z)) := by
  obtain ⟨o,l,h⟩ := budget d two prec
  exact ⟨ordered _ _ _ _ o, positive hz _ _ o l h, separated hz _ _ o l h⟩

end
end Bridge.Chain
