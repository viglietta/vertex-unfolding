import VertexDecision.Ordinary

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s : ℝ} {own : Bool} {x y z w : V2} {f : Front}

def Front.admissible : Front → Prop
  | .test h m => |h| ≤ 1/10 ∧ |m| ≤ 1
  | _ => True

private theorem outer (pos : 0 < s) (sm : s ≤ 1/10000) :
    Far (leftEnd s .station) ∧ Far (rightEnd s .station) := by
  have den : 0 < 157601-31920*s := by linarith
  have lo : 1/5 < slope s := (lt_div_iff₀ den).mpr (by linarith)
  have hi : slope s < 21/100 := (div_lt_iff₀ den).mpr (by linarith)
  simp only [leftEnd,rightEnd,Far,Box,abs_le]
  repeat' apply And.intro
  all_goals linarith

private theorem middle_support (pos : 0 < s) (sm : s ≤ 1/10000) (a : Far x) (b : Far y)
    (two : Bool) (hz : z ∈ middle s x y two) : Supported s own z := by
  cases two <;> simp [middle] at hz
  · rcases hz with rfl|rfl <;> apply a.bend b pos sm <;> norm_num
  · rw [hz]
    exact a.bend b pos sm (by norm_num) (by norm_num)

private theorem tip_support (pos : 0 < s) (sm : s ≤ 1/10000)
    (a : Far x) (b : Far y) (c : Far w)
    (tag : Bool) (hz : z ∈ tip s x y w tag) : Supported s own z := by
  simp only [tip,List.mem_append,List.mem_singleton] at hz
  rcases hz with (((rfl|h)|rfl)|h)|rfl
  · exact a.support pos sm
  · obtain ⟨t,lo,hi,rfl⟩ := caps pos sm false tag z (.inr h)
    exact a.bend b pos sm lo hi
  · exact b.support pos sm
  · obtain ⟨t,lo,hi,rfl⟩ := caps pos sm tag false z (.inl h)
    exact b.bend c pos sm lo hi
  · exact c.support pos sm

private theorem jaw_support (pos : 0 < s) (sm : s ≤ 1/10000)
    (a : Far x) (b : Far y) (c : Far w) (i j k : Bool)
    (hz : z ∈ middle s (rightEnd s .station) x i ++ tip s x y w j ++
      middle s w (leftEnd s .station) k) : Supported s own z := by
  simp only [List.mem_append] at hz
  rcases hz with (l|t)|r
  · exact middle_support pos sm (outer pos sm).2 a i l
  · exact tip_support pos sm a b c j t
  · exact middle_support pos sm c (outer pos sm).1 k r

private theorem front_support (pos : 0 < s) (sm : s ≤ 1/10000)
    (ok : f.admissible) (hz : z ∈ front s f) : Supported s own z := by
  cases f with
  | test h m =>
    have data : |h| ≤ 1/10 ∧ |m| ≤ 1 := ok
    obtain ⟨l,r⟩ := abs_le.mp data.1
    obtain ⟨p,q⟩ := abs_le.mp data.2
    have a : Far (1/4,5/2*(3+h+m/10)) := by
      simp only [Far,Box,abs_le]
      repeat' apply And.intro
      all_goals linarith
    have b : Far (-1/4,5/2*(3+h-m/10)) := by
      simp only [Far,Box,abs_le]
      repeat' apply And.intro
      all_goals linarith
    simp only [front,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with (u|(rfl|rfl))|v
    · exact middle_support pos sm (outer pos sm).2 a false u
    · exact a.support pos sm
    · exact b.support pos sm
    · exact middle_support pos sm b (outer pos sm).1 false v
  | tether =>
    have k : s^2 ≤ s := by nlinarith
    simp only [front] at hz
    apply jaw_support pos sm _ _ _ _ _ _ hz
    all_goals
      simp only [Far,Box,abs_le]
      repeat' apply And.intro
      all_goals linarith [sq_nonneg s]
  | jaw up forward =>
    cases up <;> cases forward <;> simp only [front] at hz <;>
      apply jaw_support pos sm _ _ _ _ _ _ hz <;> norm_num [Far,Box,abs_le]

theorem station_support (pos : 0 < s) (sm : s ≤ 1/10000) (ok : f.admissible)
    (z : V2) (hz : z ∈ corners (station s own f)) : Supported s own z := by
  have attachedOwner : (attached own).owns = own := by cases own <;> rfl
  have base (v : V2) (hv : v ∈ rear s (attached own)) : AtRear v ∧ Supported s own v := by
    have eq := rear_support pos sm _ hv
    rwa [attachedOwner] at eq
  have leadIn : lead s own ∈ rear s (attached own) := by
    have e := start s (attached own)
    rwa [attachedOwner] at e
  have a := base _ leadIn
  have b := base _ (finish s (attached own))
  obtain ⟨l,r⟩ := outer pos sm
  simp only [corners,Set.mem_ofPred_eq,station,List.mem_append,List.mem_singleton] at hz
  rcases hz with ((((rfl|h)|h)|h)|rfl)|h
  · exact l.support pos sm
  · obtain ⟨t,lo,hi,rfl⟩ := caps pos sm false own z (.inr h)
    exact bend_support pos sm l.1 a.1.box (.inl l) (l.support pos sm) a.2 lo hi
  · exact (base _ h).2
  · obtain ⟨t,lo,hi,rfl⟩ := caps pos sm true false z (.inl h)
    exact bend_support pos sm b.1.box r.1 (.inr r) b.2 (r.support pos sm) lo hi
  · exact r.support pos sm
  · exact front_support pos sm ok h

def Pattern.admissible : Pattern own → Prop
  | .tile _ _ _ _ => True
  | .special k => k.admissible

theorem supported {a : Pattern own} (pos : 0 < s) (sm : s ≤ 1/10000)
    (ok : a.admissible) (x : V2) (hx : x ∈ face s a) : Supported s own x := by
  cases a with
  | tile b c d valid =>
    have k := ordinary_support (a := attached own) (b := b) (c := c) (d := d) pos sm x hx
    rwa [show (attached own).owns = own by cases own <;> rfl] at k
  | special k => exact station_support (f := k) pos sm ok x hx

end VertexDecision.Lock.Plate
