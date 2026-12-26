import VertexMachine.BoardWindow

open Bloom.Search.Binary.Gen Complexity
open ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Array VertexDecision.Trace VertexDecision.Trace.Build VertexDecision.Scan

namespace VertexMachine.Board
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
set_option synthInstance.maxSize 16384

variable {A B : Type} {w : A → Word} {n m : A → ℕ} {u : B → Word}

def tag (s : Slot) (l : Bool) : Tag :=
  ((Tap.serial s).1,decide ((Tap.serial s).2.1=0),l)

theorem window_spec (L : ℕ) (v : Node) (t : Tag) :
    window L v t = true ↔ ∃ s, tag s t.2.2 = t ∧ s.used L ∧ endpoint s t.2.2 = v := by
  simp only [window,List.any_eq_true,occurs,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨f,i,j,a,b⟩,_,h,k,u,e⟩
    refine ⟨_,?_,u,e⟩
    change f=t.1 at h
    change decide (i.val=0)=t.2.1 at k
    change tag (slotAt f i j) t.2.2 = t
    rw [show tag (slotAt f i j) t.2.2 = (f,decide (i.val=0),t.2.2) by fin_cases f <;> rfl,h,k]
  · rintro ⟨s,ht,u,e⟩
    have b : (Tap.serial s).2.1 ≤ L ∧ (Tap.serial s).2.2 ≤ L := by
      cases s <;> simp [Slot.used,Tap.serial] at u ⊢ <;> omega
    let a : Tap.Address L := ((Tap.serial s).1,⟨_,Nat.lt_succ_of_le b.1⟩,
      ⟨_,Nat.lt_succ_of_le b.2⟩,0,false)
    have p : (readPort a).slot = s := by
      change slotAt (Tap.serial s).1 (Tap.serial s).2.1 (Tap.serial s).2.2 = s
      cases s <;> rfl
    refine ⟨a,(addresses L).all _,congrArg Prod.fst ht,congrArg (fun z => z.2.1) ht,?_⟩
    rw [p]
    exact ⟨u,e⟩

def sample (t : Tag) : Slot := slotAt t.1 (if t.2.1 then 0 else 1) 0

def move (s : Slot) (l : Bool) (x : Pt) : Pt :=
  s.bring x - (endpoint s l).origin 160

theorem designs_eq (s : Slot) (l : Bool) : designs (sample (tag s l)) = designs s := by
  cases s <;> rfl

theorem move_eq (s : Slot) (l : Bool) (x : Pt) :
    move (sample (tag s l)) l x = move s l x := by
  cases s <;> rename_i i j <;> cases i <;> cases l <;>
    ext <;> simp [move,sample,tag,Tap.serial,slotAt,Slot.bring,Slot.swap,Slot.origin,
      endpoint,Slot.left,Slot.right,Slot.bay,Bay.center,Bay.addr,Node.origin,Node.Y,Node.col] <;> omega

def region (s : Slot) (l : Bool) : Set Pt :=
  if l then Rail.upper (designs s) else Rail.lower (designs s)

def site (t : Tag) : Set Pt :=
  move (sample t) t.2.2 '' region (sample t) t.2.2

theorem site_eq (s : Slot) (l : Bool) :
    site (tag s l) = move s l '' region s l := by
  change move (sample (tag s l)) l '' region (sample (tag s l)) l = _
  rw [funext (move_eq s l)]
  simp only [region,designs_eq]

def kind (v : Node) : Bool × Bool := match v with
  | .main i _ => (false,decide (i = 0))
  | .aux i _ => (true,decide (i = 0))

def footprint (k : Bool × Bool) : Set Pt :=
  {x | if k.1 then middle 160 x.1 x.2 else regular 160 k.2 x.1 x.2}

theorem footprint_eq (v : Node) (x : Pt) :
    x ∈ footprint (kind v) ↔ v.foot 160 (x + v.origin 160) := by
  cases v <;> simp [footprint,kind,Node.foot,Node.origin]

def outline (k : Bool × Bool) (w : Tag → Bool) : Set Pt :=
  {x | x ∈ footprint k ∨ ∃ t, w t = true ∧ x ∈ site t}

theorem outline_eq (L : ℕ) (v : Node) (x : Pt) :
    x ∈ outline (kind v) (window L v) ↔ x + v.origin 160 ∈ paths L designs v := by
  simp only [outline,paths,Set.mem_ofPred_eq,footprint_eq,window_spec]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨t,⟨s,e,u,h⟩,m⟩
    rw [←e,site_eq] at m
    obtain ⟨z,m,rfl⟩ := m
    have q : move s t.2.2 z + v.origin 160 = s.bring z := by simp [move,h]
    rw [q]
    refine ⟨s,u,?_⟩
    cases hl : t.2.2 <;> rw [hl] at m h
    · exact Or.inr ⟨h.symm,z,m,rfl⟩
    · exact Or.inl ⟨h.symm,z,m,rfl⟩
  · rintro ⟨s,u,h⟩
    rcases h with ⟨rfl,z,m,e⟩|⟨rfl,z,m,e⟩
    · refine ⟨tag s true,⟨s,rfl,u,rfl⟩,?_⟩
      rw [site_eq]
      exact ⟨z,m,by simp [move,e,endpoint]⟩
    · refine ⟨tag s false,⟨s,rfl,u,rfl⟩,?_⟩
      rw [site_eq]
      exact ⟨z,m,by simp [move,e,endpoint]⟩

end
end VertexMachine.Board
