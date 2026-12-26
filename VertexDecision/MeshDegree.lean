import VertexDecision.RoofDegree

noncomputable section
namespace VertexDecision.Cap.Outline
open Patch
open scoped Classical
set_option synthInstance.maxSize 4096

variable {V T P : Type} {r : T} (L : Outline V T P) (special : P)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool) (chart : Chart P sel)

set_option maxHeartbeats 1000000 in
theorem rows_two : ∀ x : Socket, ∃ i j : Row, ∀ k, x ∈ Patch.cycle k → k = i ∨ k = j := by decide

theorem few_at_source (x : Vertex V P sel) (i : Raw T P) :
    Few (fun f => L.holds special sel order f x ∧ source sel f = i) 2 := by
  by_cases j : i ∈ Set.range (chosen sel)
  · obtain ⟨j,rfl⟩ := j
    exact Few.two (.inl j) (.inl j) (fun _ h => .inl (source_intact sel h.2))
  let c : Ordinary P sel := ⟨i,j⟩
  by_cases e : ∃ a, L.stamp special sel order c a = x
  · obtain ⟨a,rfl⟩ := e
    obtain ⟨k,l,t⟩ := rows_two a
    apply Few.two (.inr (k,c)) (.inr (l,c))
    intro f u
    obtain ⟨s,rfl⟩ := source_cell sel (c:=c) u.2
    rcases t _ ((L.for_cell special sel order s c a).mp u.1) with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · apply Few.weaken (n:=0) _ (by decide)
    apply Few.none
    intro f u
    obtain ⟨s,rfl⟩ := source_cell sel (c:=c) u.2
    obtain ⟨a,_,h⟩ := u.1
    exact e ⟨_,h⟩

theorem high_mesh (i : Fin 3) (d : UnitDisk P sel) :
    Few (fun f => L.holds special sel order f (.inr (i,d))) 20 := by
  have old (k : Old T P) :
      Few (fun f => L.holds special sel order f (corner (.inr (i,k)))) 20 :=
    (L.high_degree special (i,k)).fiber (source sel)
      (fun _ h => L.project special sel order h) (L.few_at_source special sel order _)
  have new (k : Row) (c : Ordinary P sel) :
      Few (fun f => L.holds special sel order f (.inr (i,Patch.tag k c))) 20 := by
    apply (L.few_at_source special sel order (.inr (i,Patch.tag k c)) c.val).weaken (by decide)
      |>.of_imp
    exact fun _ h => ⟨h,L.only_cell special sel order h⟩
  rcases d with (k|c|c|c)|c|c
  · exact old k
  · exact new 0 c
  · exact new 1 c
  · exact new 2 c
  · exact new 3 c
  · exact new 4 c

theorem disk_degree (x : UpperV V P sel) :
    Few (fun z : UnitDisk P sel × DiskMap.Panel =>
      L.allUses special sel order chart (.inr z) x) 56 := by
  have all : Few (fun _ : DiskMap.Panel => True) 56 :=
    (Few.total _).weaken DiskMap.count.1.le
  apply all.inject Prod.snd (fun _ _ => trivial)
  rintro ⟨d,f⟩ ⟨e,g⟩ ⟨a,_,h⟩ ⟨b,_,t⟩ eq
  exact Prod.ext (Glue.disjoint_places _ (mount_disjoint sel chart) (h.trans t.symm)).1 eq

theorem upper_degree [Fintype P] (val : ∀ v, Few (fun s => L.base s = v) 40)
    (x : UpperV V P sel) : Few (fun f => L.allUses special sel order chart f x) 162 := by
  rcases x with (v|⟨i,d⟩)|y
  · apply Few.split (n:=162) (m:=0)
    · exact (L.low_degree special v (val v)).fiber (source sel)
        (fun _ h => L.project special sel order (x:=.inl v) h)
        (L.few_at_source special sel order (.inl v))
    · apply Few.none
      rintro ⟨d,f⟩ ⟨j|j,_,e⟩ <;> simp [Glue.place,mount] at e
  · apply Few.weaken (n:=20+56) _ (by decide)
    exact Few.split (L.high_mesh special sel order i d)
      (L.disk_degree special sel order chart (.inl (.inr (i,d))))
  · apply Few.weaken (n:=0+56) _ (by decide)
    exact Few.split (Few.none (fun _ t => t)) (L.disk_degree special sel order chart (.inr y))

end VertexDecision.Cap.Outline
