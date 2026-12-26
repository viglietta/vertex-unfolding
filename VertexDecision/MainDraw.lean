import VertexDecision.Assemble

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open Slide (Near)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s : ℝ} {z : Slot} {i j : ℕ}
    {a : Fin 8} {t : Test} {b : Bool}


def home (Q : Fin m → Equation (Fin n)) : Main Q → Node
  | .inl g => node g.1
  | .inr ⟨p,_⟩ => p.port.owns

def solid (Q : Fin m → Equation (Fin n)) : Main Q → Prop
  | .inl _ => True
  | .inr ⟨_,i⟩ => fixed i

theorem home_used (u : Main Q) : (home Q u).used (n+3*m) := by
  rcases u with v|⟨p,i⟩
  · exact (node_used _).mpr ⟨v.1,rfl⟩
  · exact Port.support p.use

theorem solid_edge {i : Edges Q} {v : Pole} (e : rightFlag Q i = .face v) :
    solid Q ((graph Q).left i) ∧ solid Q ((graph Q).right i) ∧
    home Q ((graph Q).left i) = home Q ((graph Q).right i) := by
  rcases i with t|⟨p,i⟩|t
  · exact ⟨trivial,trivial,rfl⟩
  · change Branch.enter i = _ at e
    have f : fixed i := by rw [fixed,e]; rfl
    simp only [graph,leftEnd,rightEnd,grow]
    cases h : Branch.parent i
    · exact ⟨trivial,f,p.owner_eq⟩
    · exact ⟨ascend h f,f,rfl⟩
  · contradiction

theorem rigid_factor {u : Main Q} (f : solid Q u) (s : ℝ) :
    (describe Q (s^4) u).factor s = (2/5)^2 := by
  rcases u with g|⟨p,i⟩
  · rfl
  · have h (r : RodKind) (l : Bool) (i : Branch r l) (e : fixed i) (h m : ℝ) (b : Bool) :
        (Branch.desc h m b i).factor s = (2/5)^2 := by
      rcases i with i|i
      · rfl
      cases r <;> cases l
      all_goals first | rfl | (fin_cases i <;> first | rfl | exact (Bool.false_ne_true e).elim)
    exact h _ _ i f _ _ _

theorem index_h (i : Fin 9) (l : Bool) : ∃ t, serialH t = (l,i) := by
  by_cases h : i.val < 7
  · cases l
    · exact ⟨.inr (.inr ⟨_,h⟩),rfl⟩
    · exact ⟨.inr (.inl ⟨_,h⟩),rfl⟩
  have x : i=7 ∨ i=8 := by omega
  rcases x with rfl|rfl
  · exact ⟨.inl (.inl (!l)),by cases l <;> rfl⟩
  · exact ⟨.inl (.inr l),rfl⟩

theorem index_b (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b))
    (l : Bool) (i : Head .bar l) : ∃ t, bFace use e t = composite use e l i := by
  by_cases q : i.val < 19
  · have k : ∃ y, bankNo l y = i := by
      by_cases h : i.val < 17
      · exact ⟨.inr ⟨_,h⟩,rfl⟩
      by_cases a : i.val = 17
      · exact ⟨.inl true,Fin.ext a.symm⟩
      · exact ⟨.inl false,Fin.ext (show 18=i.val by omega)⟩
    obtain ⟨y,rfl⟩ := k
    cases l
    · exact ⟨.inr (.inr y),rfl⟩
    · exact ⟨.inr (.inl y),rfl⟩
  cases l
  · exact (q i.isLt).elim
  have r : i.val < 21 := i.isLt
  by_cases h : i.val = 19
  · exact ⟨.inl true,congrArg (composite use e true) (Fin.ext h.symm)⟩
  · exact ⟨.inl false,congrArg (composite use e true) (Fin.ext (show 20=i.val by omega))⟩

theorem is_three (e : code Q z a = some .hinge) : a = 3 := by
  cases z with
  | diagonal i j =>
    simp only [code,pair] at e
    repeat' first | split at e | simp at e
  | _ => simp only [code,testPin,pair] at e; split_ifs at e <;> first | assumption | simp at e

theorem main_cases {P : Main Q → Prop} (u : Main Q)
    (grid : ∀ g, P (.inl g)) (wire : ∀ p i, P (.inr ⟨p,.inl i⟩))
    (pair : ∀ {z a t} (use : z.used (n+3*m)) (e : code Q z a = some (.check t)) l,
      P (checkedPlate use e l))
    (hinge : ∀ {z} (use : z.used (n+3*m)) (e : code Q z 3 = some .hinge) j, P (hFace use e j))
    (bar : ∀ {z b} (use : z.used (n+3*m)) (e : code Q z 0 = some (.bar b)) j, P (bFace use e j)) :
    P u := by
  rcases u with g|⟨p,i|i⟩
  · exact grid g
  · exact wire p i
  obtain ⟨⟨z,a,l⟩,d,h,e⟩ := p
  change z.used (n+3*m) at h
  change code Q z a = some d at e
  cases d with
  | check t =>
    have u : (i : Fin 1) = ⟨0,Nat.zero_lt_one⟩ := @Subsingleton.elim (Fin 1) _ _ _
    subst i
    exact pair h e l
  | hinge =>
    obtain rfl := is_three e
    obtain ⟨j,r⟩ := index_h i l
    have k := hinge h e j
    rw [hFace,r] at k
    exact k
  | bar b =>
    obtain rfl := (Design.bar_key e).1
    obtain ⟨j,r⟩ := index_b h e l i
    change P (composite h e l i)
    rw [←r]
    exact bar h e j

namespace Design
variable (D : Design Q s)

def post (x : Main Q) (y : V2) := D.pos (home Q x) + (posts Q x).placeAt y

def originH (z : Slot) := D.atPin z 3+(0,s^2)
def originB (z : Slot) := D.atPin z 0+(0,-50)

def draw (u : Main Q) (x : V2) :=
  match u with
  | .inl _ => D.post u x
  | .inr ⟨p,i⟩ =>
    if (Branch.enter i).isSide then D.post u x else
    match describe Q (s^4) u with
    | .link => D.originH p.port.slot +
        path (if p.left then 0 else D.gap p.port.slot) (D.bend p.port.slot) x
    | .plank _ => D.originB p.port.slot + footpath (D.postBar p.port.slot) x
    | _ => D.originB p.port.slot + hat (D.postBar p.port.slot) x

def region (u : Main Q) := D.draw u '' (describe Q (s^4) u).cornerSet s

theorem aligned {u : Main Q} (h : solid Q u) (x : V2) : D.draw u x = D.post u x := by
  rcases u with g|⟨p,i⟩
  · rfl
  · change (Branch.enter i).isSide = true at h
    rw [draw,if_pos h]

theorem region_fixed {u : Main Q} (h : solid Q u) :
    D.region u = offsetBy (D.pos (home Q u))
      ((posts Q u).placeAt '' (describe Q (s^4) u).cornerSet s) := by
  rw [region,offsetBy,Set.image_image]
  exact Set.image_congr (fun x _ => D.aligned h x)

end Design
end VertexDecision.Trace.Build
