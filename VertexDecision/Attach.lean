import VertexDecision.MeshLinks
import VertexDecision.Glue
import VertexDecision.Seats

noncomputable section
namespace VertexDecision.Cap
open Flare Relation Patch

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
theorem mark_edge : ∀ m : Row, ∀ a b : Fin 3, a ≠ b →
    let x : Socket := .inr (m,a)
    let y : Socket := .inr (m,b)
    ((x,y) ∈ perimeter ∨ (y,x) ∈ perimeter) ∧ (∃ k, Patch.step k x y) := by decide

namespace Outline
open scoped Classical
variable {V T P : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)

abbrev UnitDisk (P : Type) (sel : Nonroot r → Fin 3) := Disk T P (Ordinary P sel)

def ready (x y : Vertex V P sel) := L.edge special sel order x y ∧
  ∃! f, L.Touch special sel order x y f

theorem edge_symm {x y : Vertex V P sel} (a : L.edge special sel order x y) :
    L.edge special sel order y x := by
  rcases a with ⟨u,v,⟨i,d⟩,rfl,rfl⟩|⟨k,c,u,v,e,rfl,rfl⟩
  · exact .inl ⟨v,u,⟨i,d.symm⟩,rfl,rfl⟩
  · exact .inr ⟨k,c,v,u,e.symm,rfl,rfl⟩

theorem ready_back {x y : Vertex V P sel} (a : L.ready special sel order x y) :
    L.ready special sel order y x := by
  refine ⟨L.edge_symm special sel order a.1,?_⟩
  have rev : L.Touch special sel order y x = L.Touch special sel order x y :=
    funext fun _ => propext and_comm
  rw [rev]
  exact a.2

theorem edge_simple (x : Vertex V P sel) : ¬L.edge special sel order x x := by
  rintro (⟨u,v,⟨i,d⟩,e,g⟩|⟨k,c,u,v,h,e,g⟩)
  · exact ((L.face_edges special i u v).mp d).1 (corner_injective (e.trans g.symm))
  · exact (local_counts h).1 (L.stamp_inj special sel order c (e.trans g.symm))

theorem ready_border {x y : Corner V T P} (a : L.Border special x y) :
    L.ready special sel order (corner x) (corner y) := by
  obtain ⟨i,e⟩ := L.border_live special a
  exact ⟨.inl ⟨x,y,⟨i,.inl e⟩,rfl,rfl⟩,L.old_border special sel order a⟩

theorem hub_ready (t : T) (a b : Fin 3) (ne : a ≠ b) :
    L.ready special sel order (.inr (a,along (interior t))) (.inr (b,along (interior t))) := by
  rcases (by decide : ∀ a b : Fin 3, a ≠ b → b = a+2 ∨ a = b+2) a b ne with e|e
  · subst b
    exact L.ready_border special sel order (.opening (a,t))
  · subst a
    exact L.ready_back special sel order (L.ready_border special sel order (.opening (b,t)))

theorem mark_ready (m : Row) (c : Ordinary P sel) (a b : Fin 3) (ne : a ≠ b) :
    L.ready special sel order (.inr (a,Patch.tag m c)) (.inr (b,Patch.tag m c)) := by
  obtain ⟨per,k,st⟩ := mark_edge m a b ne
  refine ⟨.inr ⟨k,c,_,_,st,rfl,rfl⟩,?_⟩
  rcases L.counts_in_cell special sel order c st (.inl ⟨_,rfl⟩) with ⟨_,p⟩|⟨⟨u,v⟩,_⟩
  · exact p
  · exact (per.elim u v).elim

theorem slot_base_missing (p : P) (b : Bool) :
    ¬ ∃ f, L.Touch special sel order (corner (S b p 0)) (corner (S b p 2)) f := by
  rintro ⟨f,g,h⟩
  have q := L.project special sel order g
  have w := L.project special sel order h
  let i := source sel f
  have ne : (S b p 0 : Corner V T P) ≠ S b p 2 := by simp [S,slot]
  rcases (L.face_edges special i _ _).mpr ⟨ne,q,w⟩ with a|a
  · have eq := (L.darts special a).1
    simp [lookup] at eq
  · have eq := (L.darts special a).1
    have e : i = atSlot 0 b p := by simpa [lookup,eq_comm,atSlot] using eq
    change L.uses special i (S b p 2) at w
    rw [e] at w
    cases b <;> by_cases hp : p = special <;>
      simp [uses,roof,notch,entryFan,hp,Triangle.has,S,slot,first,second,hub,interior] at w

def gap (d : UnitDisk P sel) (a b : Fin 3) :=
  (∃ p, d = along (first p) ∨ d = along (second p)) ∧
  ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0))

theorem gap_empty {d : UnitDisk P sel} {a b : Fin 3} (h : gap sel d a b) :
    ¬ ∃ f, L.Touch special sel order (.inr (a,d)) (.inr (b,d)) f := by
  rcases h with ⟨⟨p,rfl|rfl⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact L.slot_base_missing special sel order p false
  · rintro ⟨f,u,v⟩
    exact L.slot_base_missing special sel order p false ⟨f,v,u⟩
  · exact L.slot_base_missing special sel order p true
  · rintro ⟨f,u,v⟩
    exact L.slot_base_missing special sel order p true ⟨f,v,u⟩

theorem slot_ready (p : P) (c : Bool) (a b : Fin 3) (ne : a ≠ b)
    (free : ¬((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0))) :
    L.ready special sel order (corner (S c p a)) (corner (S c p b)) := by
  have h : ∀ a b : Fin 3, a ≠ b → ¬((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
    decide
  rcases h a b ne free with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact L.ready_border special sel order (.first c p)
  · exact L.ready_back special sel order (L.ready_border special sel order (.first c p))
  · exact L.ready_border special sel order (.second c p)
  · exact L.ready_back special sel order (L.ready_border special sel order (.second c p))

theorem rim_ready (d : UnitDisk P sel) (a b : Fin 3) (ne : a ≠ b) (ok : ¬gap sel d a b) :
    L.ready special sel order (.inr (a,d)) (.inr (b,d)) := by
  rcases d with (((t|p)|p)|(i|i|i))|(i|i)
  · exact L.hub_ready special sel order t a b ne
  · exact L.slot_ready special sel order p false a b ne (fun z => ok ⟨⟨p,.inl rfl⟩,z⟩)
  · exact L.slot_ready special sel order p true a b ne (fun z => ok ⟨⟨p,.inr rfl⟩,z⟩)
  · exact L.mark_ready special sel order 0 i a b ne
  · exact L.mark_ready special sel order 1 i a b ne
  · exact L.mark_ready special sel order 2 i a b ne
  · exact L.mark_ready special sel order 3 i a b ne
  · exact L.mark_ready special sel order 4 i a b ne

abbrev Chart (P : Type) (sel : Nonroot r → Fin 3) := UnitDisk P sel → Fin 3 ≃ Fin 3
variable (chart : Chart P sel)

def mount (d : UnitDisk P sel) (k : Fin 3) : Vertex V P sel := .inr (chart d k,d)

theorem mount_disjoint : Glue.Disjoint (mount (V := V) sel chart) := by
  intro d i e j h
  obtain ⟨a,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
  exact ⟨rfl,(chart d).injective a⟩

theorem mount_free : Glue.Free (mount sel chart) (L.holds special sel order) := by
  intro d i j ne f g a b c k
  by_cases gap' : gap sel d (chart d i) (chart d j)
  · exact (L.gap_empty special sel order gap' ⟨f,a,b⟩).elim
  obtain ⟨_,_,uniq⟩ := (L.rim_ready special sel order d _ _ ((chart d).injective.ne ne) gap').2
  exact (uniq f ⟨a,b⟩).trans (uniq g ⟨c,k⟩).symm

theorem mount_anchored : Glue.Anchored (mount sel chart) (L.edge special sel order) := by
  intro d k
  let a := chart d k
  let b : Fin 3 := if a = 1 then 0 else 1
  have ne : a ≠ b := by unfold b; split <;> simp_all
  have ok : ¬gap sel d a b := by
    rintro ⟨_,h⟩
    unfold b at h
    split at h <;> grind
  refine ⟨(chart d).symm b,fun e => ne (by
    change chart d k = b
    rw [e,Equiv.apply_symm_apply]),?_⟩
  simp only [mount,Equiv.apply_symm_apply]
  exact (L.rim_ready special sel order d a b ne ok).1

def allUses := Glue.uses (mount sel chart) (L.holds special sel order)
def allEdges := Glue.edge (mount sel chart) (L.edge special sel order)

theorem all_counts {x y} (e : L.allEdges special sel order chart x y) :
    Glue.counts (Glue.onBoth (L.allUses special sel order chart) x y) :=
  Glue.multiplicities _ _ _ (mount_disjoint sel chart) (L.mount_free special sel order chart)
    (L.edge_simple special sel order) (fun _ _ => L.mesh_counts special sel order) e

theorem all_rims (d : UnitDisk P sel) (i j : Fin 3) (ne : i ≠ j) :
    let t := Glue.onBoth (L.allUses special sel order chart)
      (.inl (mount sel chart d i)) (.inl (mount sel chart d j))
    (gap sel d (chart d i) (chart d j) ∧ ∃! f, t f) ∨
    (¬gap sel d (chart d i) (chart d j) ∧ ExactlyTwo t) := by
  rcases Glue.boundary_count _ _ (mount_disjoint sel chart)
      (L.mount_free special sel order chart) d ne with ⟨old,both⟩|⟨empty,single⟩
  · exact .inr ⟨fun h => L.gap_empty special sel order h old,both⟩
  · refine .inl ⟨?_,single⟩
    by_contra h
    exact empty (L.rim_ready special sel order d _ _ ((chart d).injective.ne ne) h).2.exists

theorem all_links [Fintype T] [Fintype P]
    (count : Fintype.card T + 2 = Fintype.card (Option P)) :
    let H := L.allUses special sel order chart
    let E := L.allEdges special sel order chart
    ∀ x a b, linkNodes H E x a → linkNodes H E x b →
      ReflTransGen (linkEdges H E x) a b :=
  Glue.links _ _ _ (L.mount_anchored special sel order chart)
    (L.mesh_links special sel order count)

def panel (x : Address P sel) (n : Fin 8) : UnitDisk P sel × DiskMap.Panel :=
  (x.2, DiskMap.side (DiskMap.reserve ((chart x.2).symm x.1) n))

theorem panel_injective {x y : Address P sel} {i j : Fin 8}
    (h : panel sel chart x i = panel sel chart y j) : x = y ∧ i = j := by
  rcases x with ⟨a,d⟩
  rcases y with ⟨b,e⟩
  obtain ⟨rfl,q⟩ := Prod.mk.inj h
  have eq : DiskMap.reserve ((chart d).symm a) i =
      DiskMap.reserve ((chart d).symm b) j := congrArg Prod.snd q
  have z := DiskMap.reserves_inj eq
  exact ⟨Prod.ext ((chart d).symm.injective z.1) rfl,z.2⟩

theorem panel_contact (x : Address P sel) (n : Fin 8) :
    L.allUses special sel order chart (.inr (panel sel chart x n)) (.inl (.inr x)) := by
  rcases x with ⟨a,d⟩
  refine ⟨.inl ((chart d).symm a),⟨rfl,.inl (DiskMap.reservation _ _).1⟩,?_⟩
  simp [Glue.place,mount]

theorem dispatch (rim : Bool → P → Fin 3) (which : Ordinary P sel → Row → Bool → Bool)
    (G : Links T (Nonroot r)) (hit : L.Hits G sel) :
    let G' := L.structureGraph special G sel order
    let x := L.assigned special rim sel order which
    ∃ pickPanel : (Edge r P (Ordinary P sel) × Bool) → UnitDisk P sel × DiskMap.Panel,
      Function.Injective pickPanel ∧
      ∀ q, (pickPanel q).1 = (if q.2 then G'.right q.1 else G'.left q.1) ∧
        L.allUses special sel order chart (.inr (pickPanel q)) (.inl (.inr (x q.1 q.2))) := by
  obtain ⟨num,inj,ends⟩ := L.seat_plan special rim sel order which G hit
  refine ⟨fun q => panel sel chart (L.assigned special rim sel order which q.1 q.2) (num q),?_,?_⟩
  · intro u v eq
    have h := panel_injective sel chart eq
    exact inj (Prod.ext h.1 h.2)
  · rintro ⟨e,b⟩
    refine ⟨?_,L.panel_contact special sel order chart _ _⟩
    cases b
    · exact (ends e).1
    · exact (ends e).2

end Outline
end VertexDecision.Cap
