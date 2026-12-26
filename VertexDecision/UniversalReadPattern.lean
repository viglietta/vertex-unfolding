import VertexDecision.UniversalReadJoint
import VertexDecision.ConnectorProbe

noncomputable section
namespace VertexDecision.Ten.World
open Flare Connector

variable {S T : Set V2} {L r q : ℝ} {m : ℕ} {j : Bool}

def Inlet (S : Set V2) (u v : ℝ) :=
  0 ∈ S ∧ Ray S 0 (-1,-u) ∧ Ray S 0 (1,v)

def Outlet (S : Set V2) (p : V2) (v w : ℝ) :=
  p ∈ S ∧ Ray S p (-1,w) ∧ Ray S p (1,-v)

theorem combine {p : V2} {u v w : ℝ} (o : Outlet S p v w) (i : Inlet T u v) :
    Rim S T p u v w :=
  ⟨o.1,i.1,i.2.1,i.2.2,o.2.1,o.2.2⟩

def Back (S : Set V2) := (0 : V2) ∈ S ∧ Narrow.d ∈ S ∧ Narrow.w ∈ S

theorem back_left (x : Back S) : Ray S 0 (-1,-(625/24951)) := by
  refine ⟨24951/25000,by norm_num,?_⟩
  rw [show (0 : V2) + (24951/25000:ℝ) • ((-1,-(625/24951)) : V2) = Narrow.d by
    ext <;> norm_num [Narrow.d]]
  exact x.2.1

theorem early (cv : Convex ℝ S) (c : ∀ i, Narrow.vertex (1/50) i ∈ S) :
    Contains S ∧ Back S ∧ Narrow.tipCorner ∈ S ∧ Inlet S (625/24951) (1/50) ∧
    Outlet S (3,3/500) (1/50) 0 := by
  have a : Back S := by
    refine ⟨?_,?_,?_⟩
    · convert c 1 using 1; ext <;> norm_num [Narrow.vertex,Narrow.model,Narrow.changeY]
    · convert c 0 using 1; ext <;> norm_num [Narrow.vertex,Narrow.model,Narrow.changeY,Narrow.d]
    · convert c 7 using 1; ext <;> norm_num [Narrow.vertex,Narrow.model,Narrow.changeY,Narrow.w]
  have t : Narrow.tipCorner ∈ S := by
    convert c 5 using 1; ext <;> norm_num [Narrow.vertex,Narrow.model,Narrow.changeY,Narrow.tipCorner]
  refine ⟨?_,a,t,⟨a.1,back_left a,3/10,by norm_num,?_⟩,?_,
    ⟨27/10,by norm_num,?_⟩,⟨2/5,by norm_num,?_⟩⟩
  · intro x y xl xh yl yh
    apply Shape.triangle cv a.2.1 a.2.2 t <;>
      norm_num [Plane.det,Narrow.d,Narrow.w,Narrow.tipCorner] <;> linarith only [xl,xh,yl,yh]
  · convert c 2 using 1; ext <;> norm_num [Narrow.vertex,Narrow.model,Narrow.changeY]
  · convert c 3 using 1; ext <;> norm_num [Narrow.vertex,Narrow.model,Narrow.changeY]
  · convert c 2 using 1; ext <;> norm_num [Narrow.vertex,Narrow.model,Narrow.changeY]
  · convert c 4 using 1; ext <;> norm_num [Narrow.vertex,Narrow.model,Narrow.changeY]

theorem special (m : ℕ) (c : ∀ i, Shape.U r i ∈ S) (d : ∀ i, Shape.V r i ∈ T) :
    Back S ∧ changedTip ∈ S ∧ Inlet S (625/24951) (1/50) ∧
    Outlet S (anchor r m (m+1)) (-r/50) (-25/16874) ∧
    Back T ∧ stop ∈ T ∧ Inlet T (625/24951) (-r/50) ∧
    Outlet T (anchor r m (m+2)) r (997/1350*r) := by
  obtain ⟨a,b,e,f,g,h,i,t,_,k⟩ := Shape.pins r m
  obtain ⟨u,v,w,x,y,z⟩ := Shape.rays r
  have p : Back S := ⟨b ▸ c 1,a ▸ c 0,g ▸ c 8⟩
  have o : Back T := ⟨i ▸ d 1,h ▸ d 0,k ▸ d 7⟩
  refine ⟨p,f ▸ c 5,⟨p.1,back_left p,3/10,by norm_num,?_⟩,
    ⟨e ▸ c 3,⟨16874/6250,by norm_num,?_⟩,2/5,by norm_num,?_⟩,
    o,?_,⟨o.1,back_left o,3/10,by norm_num,?_⟩,
    t ▸ d 3,⟨27/10,by norm_num,?_⟩,2/5,by norm_num,?_⟩
  · rw [zero_add,← u]; exact c 2
  · rw [← e,← v,add_sub_cancel]; exact c 2
  · rw [← e,neg_div,neg_neg,← w,add_sub_cancel]; exact c 4
  · convert d 6 using 1; ext <;> norm_num [stop,Shape.V,Shape.point,Shape.Vdata]
  · rw [zero_add,← x]; exact d 2
  · rw [← t,← y,add_sub_cancel]; exact d 2
  rw [← t,← z,add_sub_cancel]; exact d 4

def key (L : ℝ) (j : Bool) := if j then short L else long L

theorem last (big : 40000 ≤ L) (cv : Convex ℝ S)
    (c : ∀ i, localize L (long L) (short L) j i ∈ S) :
    0 < key L j ∧ key L j ≤ 1/20000 ∧ 574/1000 ≤ L*key L j ∧
    Contains S ∧ 0 ∈ S ∧ d0 (key L j) ∈ S ∧ w0 ∈ S ∧
    Inlet S (3/2 * key L j) (key L j) := by
  obtain ⟨h,l,k,_⟩ := design big
  obtain ⟨b,o,d,w⟩ := h.branch j cv c
  have p : 0 < key L j ∧ key L j ≤ 1/20000 ∧ 574/1000 ≤ L*key L j := by
    cases j
    · exact ⟨h.p,h.u,l⟩
    exact ⟨h.p',h.u',k⟩
  refine ⟨p.1,p.2.1,p.2.2,b,o,d,w,o,⟨1,by norm_num,?_⟩,?_⟩
  · rw [zero_add,one_smul]
    exact d
  cases j
  · refine ⟨2*L,by linarith only [big],?_⟩
    convert c 2 using 1; ext <;> simp [localize,plate,key]
  refine ⟨L,by linarith only [big],?_⟩
  convert c 2 using 1; ext <;> simp [localize,plate,key]

structure Layout (D : ℕ → Set V2) (m : ℕ) (L : ℝ) (j : Bool) : Prop where
  big : 40000 ≤ L
  convex : ∀ i, i ≤ m+3 → Convex ℝ (D i)
  lead : ∀ i, i ≤ m → ∀ n, Narrow.vertex (1/50) n ∈ D i
  pen : ∀ n, Shape.U (key L j) n ∈ D (m+1)
  tail : ∀ n, Shape.V (key L j) n ∈ D (m+2)
  connector : ∀ i, localize L (long L) (short L) j i ∈ D (m+3)

theorem Layout.pattern {D : ℕ → Set V2} (h : Layout D m L j) :
    Pattern D m L (key L j) ∧ stop ∈ D (m+2) := by
  obtain ⟨pos,cap,s,b,o,d,w,fin⟩ := last h.big (h.convex _ le_rfl) h.connector
  obtain ⟨bp,tip,ip,op,bt,z,it,ot⟩ := special m h.pen h.tail
  have e (i : ℕ) (a : i ≤ m) := early (h.convex i (by omega)) (h.lead i a)
  refine ⟨⟨pos,cap,s,?_,?_,fun i hi => (e i hi).2.2.1,tip,?_,o,d,w⟩,z⟩
  · intro i hi
    by_cases u : i=m+2
    · subst i
      simp only [angles,↓reduceIte]
      exact combine ot fin
    by_cases v : i=m+1
    · subst i
      simp only [angles,ite_eq_right u,↓reduceIte]
      exact combine op it
    have a := (e i (by omega)).2.2.2.2
    simp only [angles,anchor,ite_eq_right u,ite_eq_right v]
    apply combine a
    by_cases t : i=m
    · subst i; exact ip
    exact (e (i+1) (by omega)).2.2.2.1
  · intro i hi
    by_cases x : i=m+3
    · subst i; exact b
    by_cases y : i=m+2
    · subst i; exact Shape.V_contains (h.convex _ (by omega)) h.tail
    by_cases z : i=m+1
    · subst i; exact Shape.U_contains (h.convex _ (by omega)) h.pen
    exact (e i (by omega)).1
  intro i hi
  by_cases x : i+2=m+2
  · rw [x]; exact bt
  by_cases y : i+2=m+1
  · rw [y]; exact bp
  exact (e (i+2) (by omega)).2.1

theorem mouth (big : 40000 ≤ L) (cv : Convex ℝ T)
    (low : ∀ i, plate L (long L) (short L) i ∈ S) (zero : 0 ∈ T)
    (shortFace : ∀ j, Test T j L L (11/20/L) 0) : Mouth S T L := by
  have p : 0 < L := by linarith
  have h := (design big).1
  have mark (j : Bool) : mirror j (-L,11/20) ∈ T := by
    have q := shortFace j
    have e := cv q.left q.right (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    convert e using 1
    cases j <;> ext <;> simp [mirror,Narrow.signX,flank] <;> field_simp <;> ring
  refine ⟨⟨2*L*long L,L*short L,by linarith only [h.lo],h.hi.le,
    by linarith only [h.lo'],h.hi'.le,?_,?_⟩,⟨mark false,?_⟩,?_,zero⟩
  · simpa [plate] using low 1
  · simpa [plate] using low 3
  · simpa [mirror,Narrow.signX] using mark true
  change ((0,0):V2) ∈ S
  exact low 2

end VertexDecision.Ten.World
