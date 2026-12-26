import VertexDecision.DiskShortSeats
import VertexDecision.Few

namespace VertexDecision.DiskSection.ShortBand

abbrev Pt := Fin 3 ⊕ Option Index
abbrev Panel := Bool × Index

def base (k : Fin 3) : Pt := .inl k
def band (i : Index) : Pt := .inr (some i)
def tip : Pt := .inr none
def before (i : Index) : Index := i - 1
def side (i : Index) : Panel := (false,i)
def cap (i : Index) : Panel := (true,i)

theorem count : Fintype.card Panel = 44 ∧ Fintype.card Pt = 26 := by
  simp [Panel,Pt,Index,Fintype.card_sum,Fintype.card_prod,Fintype.card_option]

def seq (g : Fin 3) (i : Index) : List Pt :=
  if orig g i = orig g (next i) then [base (orig g i),band i,band (next i)]
  else [base (orig g i),band i,band (next i),base (orig g (next i))]

def cycle (g : Fin 3) (f : Panel) : List Pt :=
  if f.1 then [tip,band (next f.2),band f.2] else seq g f.2

def sees (g : Fin 3) (i : Index) (k : Fin 3) := orig g i = k ∨ orig g (next i) = k

instance (g : Fin 3) (i : Index) (k : Fin 3) : Decidable (sees g i k) := by
  unfold sees
  infer_instance

def has (g : Fin 3) (f : Panel) : Pt → Prop
  | .inl k => f.1 = false ∧ sees g f.2 k
  | .inr (some j) => f.2 = j ∨ next f.2 = j
  | .inr none => f.1 = true

theorem cycle_has (g : Fin 3) (f : Panel) (x : Pt) : x ∈ cycle g f ↔ has g f x := by
  rcases f with ⟨b,i⟩
  rcases x with k|(_|j) <;> cases b <;> by_cases e : orig g i = orig g (next i) <;>
    simp [cycle,has,base,band,tip,seq,sees,e,eq_comm,or_comm]

set_option maxRecDepth 5000 in
theorem cycle_simple : ∀ g f, (cycle g f).Nodup ∧ 3 ≤ (cycle g f).length ∧
    (cycle g f).length ≤ 4 := by decide

@[simp] theorem next_before : ∀ i, next (before i) = i := by decide
@[simp] theorem before_next : ∀ i, before (next i) = i := by decide
theorem next_ne : ∀ i, next i ≠ i := by decide
theorem before_ne : ∀ i, before i ≠ i := by decide

theorem access (g k : Fin 3) (n : Fin (capacity g k)) :
    cycle g (side (reserve g k n)) =
      [base k,band (reserve g k n),band (next (reserve g k n))] := by
  simp [cycle,side,seq,(reservation g k n).1,(reservation g k n).2]

theorem band_iff (g : Fin 3) (f : Panel) (i : Index) :
    has g f (band i) ↔ f.2 = i ∨ f.2 = before i := by
  change f.2 = i ∨ next f.2 = i ↔ _
  rw [show next f.2 = i ↔ f.2 = before i from
    ⟨fun h => by rw [← h,before_next], fun h => by rw [h,next_before]⟩]

set_option maxRecDepth 5000 in
theorem rim_size : ∀ g k, (Finset.univ.filter (fun i => sees g i k)).card =
    capacity g k + 2 := by decide

theorem rim_bound (g k : Fin 3) :
    Few (fun f => has g f (.inl k)) (capacity g k + 2) := by
  have reach : Few (fun i => sees g i k) (capacity g k + 2) :=
    ⟨_,(rim_size g k).le,fun i h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  exact reach.map side (fun f h => ⟨_,h.2,Prod.ext h.1.symm rfl⟩)

theorem band_bound (g : Fin 3) (i : Index) : Few (fun f => has g f (band i)) 4 := by
  have two : Few (fun _ : Bool => True) 2 := by simpa using Few.total (fun _ : Bool => True)
  apply two.fiber (m:=2) Prod.fst (fun _ _ => trivial)
  intro b
  apply Few.two (b,i) (b,before i)
  intro f h
  exact ((band_iff g f i).mp h.1).imp (Prod.ext h.2) (Prod.ext h.2)

theorem inner_bound (g : Fin 3) (i : Option Index) :
    Few (fun f => has g f (.inr i)) 22 := by
  cases i with
  | none =>
    have all : Few (fun _ : Index => True) 22 := by simpa using Few.total (fun _ : Index => True)
    exact all.inject Prod.snd (fun _ _ => trivial)
      (fun _ _ h k e => Prod.ext (h.trans k.symm) e)
  | some i => exact (band_bound g i).weaken (by decide)

theorem arity (g : Fin 3) (f : Panel) : Few (has g f) 4 := by
  refine ⟨(cycle g f).toFinset,?_,fun x h => List.mem_toFinset.mpr ((cycle_has g f x).mpr h)⟩
  rw [List.toFinset_card_of_nodup (cycle_simple g f).1]
  exact (cycle_simple g f).2.2

end VertexDecision.DiskSection.ShortBand
