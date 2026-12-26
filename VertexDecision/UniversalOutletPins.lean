import VertexDecision.UniversalOutletSites

noncomputable section
namespace VertexDecision.Universal.Outlet
open Trace Trace.Build Wire
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (LeadsOf)
set_option maxRecDepth 4096

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def rank : Joint u hu Q → ℕ := Sum.elim (fun s => s.2.val) (fun _ => 57)

theorem drops {a b : Joint u hu Q} (e : start a = stop b) : rank b < rank a := by
  rcases a with s|l
  · by_cases h : s.2.val = 0
    · have eq : start (.inl s : Joint u hu Q) = Trunk.place s.1.host := by
        change fromAt s = s.1.port.point 46
        simp only [fromAt,orig,h,ite_true,VertexDecision.Universal.Wire.at_zero]
      exact (off_grid b s.1.host (e.symm.trans eq)).elim
    have g : stop (.inl (up s h) : Joint u hu Q) = stop b := (before s h).symm.trans e
    rw [← stop_inj g]
    exact desc h
  have g : stop (.inl (mouth l) : Joint u hu Q) = stop b := e
  rw [← stop_inj g]
  have small (r : RodKind) : extent r ≤ 57 := by cases r <;> decide
  exact (mouth l).2.isLt.trans_le (small _)

def side : (Joint u hu Q × Bool) → Pt
  | (a,false) => start a
  | (a,true) => stop a

def pos (i : Joint u hu Q × Bool) : XY := Trunk.post u (side i) (side (i.1,!i.2))

theorem valid (i : Joint u hu Q × Bool) : step (side i) (side (i.1,!i.2)) := by
  rcases i with ⟨a,_|_⟩
  · exact leg a
  exact Trunk.back (leg a)

theorem pos_inj : Function.Injective (pos (Q:=Q) (hu:=hu)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  obtain ⟨g,k⟩ := Trunk.post_inj hu (valid (a,i)) (valid (b,j)) h
  cases i <;> cases j
  · exact Prod.ext (stop_inj k) rfl
  · exact (Nat.lt_asymm (drops g) (drops k.symm)).elim
  · exact (Nat.lt_asymm (drops k) (drops g.symm)).elim
  exact Prod.ext (stop_inj g) rfl

theorem avoids {L : ℕ} (i : Joint u hu Q × Bool) (t : Trunk.Tie L) :
    pos i ≠ (Trunk.tie u t).left := by
  obtain ⟨e,b⟩ := t
  rw [Trunk.post_eq]
  intro eq
  obtain ⟨x,y⟩ := Trunk.post_inj hu (valid i) (Trunk.port_step e b) eq
  rcases i with ⟨a,_|_⟩
  · exact off_grid a _ y
  exact off_grid a _ x

def addr : Extra u hu Q → Joint u hu Q × Bool
  | .inl (s,b) => (.inl s,b)
  | .inr l => (.inr l,false)

def exit (l : LeadsOf u hu Q) : Joint u hu Q × Bool := (.inr l,true)

theorem addr_inj : Function.Injective (addr (Q:=Q) (hu:=hu)) := by
  rintro (⟨s,b⟩|l) (⟨t,c⟩|k) <;> simp [addr]

theorem distinct (l : LeadsOf u hu Q) (e : Extra u hu Q) : exit l ≠ addr e := by
  rcases e with ⟨s,b⟩|k <;> simp [exit,addr]

theorem entry (e : Extra u hu Q) : (tie u hu e).left = pos (addr e) := by
  rcases e with ⟨s,_|_⟩|l <;> rfl

theorem terminal (l : LeadsOf u hu Q) : (route u hu Q).site l = pos (exit l) := rfl

theorem unique : Function.Injective (route u hu Q).site := by
  intro a b e
  exact Sum.inr.inj (congrArg Prod.fst (pos_inj (show pos (exit a) = pos (exit b) from e)))

theorem unused (l : LeadsOf u hu Q) {p : Pin (Frame u hu Q)}
    (h : p ∈ (frame u hu Q).pins) : (route u hu Q).site l ≠ p.left := by
  rw [terminal]
  rcases List.mem_append.mp h with a|b
  · obtain ⟨q,k,rfl⟩ := List.mem_map.mp a
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp k
    exact avoids _ _
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp b
  rw [entry]
  exact pos_inj.ne (distinct l e)

end VertexDecision.Universal.Outlet
