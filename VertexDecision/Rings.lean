import VertexDecision.Squares
import VertexDecision.Trunks

namespace VertexDecision.Trace

def ring : Set Pt := {p | offset p.1 p.2}

theorem few_offsets {x y : ℤ} (hx : offset x y) :
    (x=1 ∧ y=0) ∨ (x=1 ∧ y=1) ∨ (x=0 ∧ y=1) ∨ (x= -1 ∧ y=1) ∨ (x= -1 ∧ y=0) ∨ (x= -1 ∧ y= -1) ∨ (x=0 ∧ y= -1) ∨ (x=1 ∧ y= -1) ∨ (x=2 ∧ y=0) ∨ (x=0 ∧ y=2) ∨ (x= -2 ∧ y=0) ∨ (x=0 ∧ y= -2) := by
  simp only [offset,abs_eq_max_neg] at hx
  have ex : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases ex with rfl|rfl|rfl|rfl|rfl <;> norm_num at hx ⊢ <;> omega

set_option maxHeartbeats 500000 in
theorem ring_connected : connected ring (1,0) := by
  have r0 : walk ring (1,0) (1,0) := .refl
  have r1 : walk ring (1,0) (1,1) :=
    r0.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r2 : walk ring (1,0) (0,1) :=
    r1.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r3 : walk ring (1,0) (-1,1) :=
    r2.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r4 : walk ring (1,0) (-1,0) :=
    r3.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r5 : walk ring (1,0) (-1,-1) :=
    r4.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r6 : walk ring (1,0) (0,-1) :=
    r5.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r7 : walk ring (1,0) (1,-1) :=
    r6.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r8 : walk ring (1,0) (2,0) :=
    r0.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r9 : walk ring (1,0) (0,2) :=
    r2.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r10 : walk ring (1,0) (-2,0) :=
    r4.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  have r11 : walk ring (1,0) (0,-2) :=
    r6.tail ⟨by norm_num [ring,offset],by norm_num [ring,offset],by norm_num [step]⟩
  refine ⟨by norm_num [ring,offset],?_⟩
  rintro ⟨x,y⟩ hx
  change offset x y at hx
  have few := few_offsets hx
  rcases few with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

def start (p : Pt) : Pt := (1,0) + anchor p

theorem stamp_connected (p : Pt) : connected (stamp p) (start p) :=
  ring_connected.shift (anchor p)

theorem common {p q : Pt} (e : step p q) :
    ∃ z, z ∈ stamp p ∧ z ∈ stamp q := by
  have h := step_split e
  refine ⟨(2*(p.1+q.1),2*(p.2+q.2)),?_⟩
  simp only [stamp,Set.mem_ofPred,offset,abs_eq_max_neg]
  omega

variable {p q : Pt} {S : Set Pt}

theorem inside (a : p ∈ S) (b : q ∈ stamp p) :
    walk (expand S) (start p) q := by
  have h := (stamp_connected p).2 q b
  exact h.map id (fun _ e => ⟨p,a,e⟩) (fun _ _ e => e)

theorem travel (h : walk S p q) : walk (expand S) (start p) (start q) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨z,u,v⟩ := common e.2.2
    exact (ih.trans (inside e.1 u)).trans (inside e.2.1 v).reverse

theorem connected.expand_path (h : connected S p) : connected (expand S) (start p) := by
  refine ⟨⟨p,h.1,(stamp_connected p).1⟩,?_⟩
  rintro x ⟨y,a,b⟩
  exact (travel (h.2 y a)).trans (inside a b)

theorem expand_finite (h : S.Finite) : (expand S).Finite := by
  have f (p : Pt) : (stamp p).Finite := by
    have few : (stamp p) ⊆ (fun a => a+anchor p) '' ({(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1),(2,0),(0,2),(-2,0),(0,-2)} : Set Pt) := by
      intro q w
      refine ⟨q-anchor p,?_,sub_add_cancel _ _⟩
      change offset _ _ at w
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.ext_iff,Prod.fst_sub,
        Prod.snd_sub,anchor]
      exact few_offsets w
    exact Set.Finite.subset (Set.Finite.image _ (by simp)) few
  have e : expand S = ⋃ p ∈ S, stamp p := by ext; simp [expand]
  rw [e]
  exact h.biUnion (fun p _ => f p)

end VertexDecision.Trace
