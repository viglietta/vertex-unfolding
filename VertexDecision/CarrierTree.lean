import VertexDecision.GridCells

noncomputable section
namespace VertexDecision.Trace
open Array.Spine
open scoped Classical

variable {L : ℕ} {A : Plans} {p q : Pt} {v : Node} {s : Slot}

theorem near_origin (h : v.foot 160 p) : near 3201 p (v.origin 160) := by
  have := v.box h
  simp only [near,abs_lt]
  omega

theorem near_slot (h : s.joins (A s) v p) : near 3842 s.origin (v.origin 160) := by
  have g (z : Pt) (u : near 641 z 0) (w : v.foot 160 (s.bring z)) :
      near 3842 s.origin (v.origin 160) := by
    have b := (s.keep_near _ _ _).mpr u
    rw [s.centered] at b
    exact b.flip.plus (near_origin w)
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact g (-640,0) (by norm_num [near]) (by rw [s.entry_eq]; exact (s.ports (by decide)).1)
  · exact g (640,0) (by norm_num [near]) (by rw [s.exit_eq]; exact (s.ports (by decide)).2)

theorem paths_size (h : p ∈ paths L A v) : near 4483 p (v.origin 160) := by
  rcases h with e|⟨s,_,e⟩
  · exact (near_origin e).mono (by decide)
  · exact (Slot.collar e).1.plus (near_slot e)

theorem carrier_size (h : p ∈ carrier L A v) : near 18000 p (anchor (v.origin 160)) := by
  obtain ⟨q,u,w⟩ := h
  have z := paths_size u
  have t := bound_stamp w
  simp only [near,anchor,abs_le,abs_lt] at z t ⊢
  omega

abbrev Pad (L : ℕ) (A : Plans) (v : Node) := ↥(carrier L A v)
def addr (z : Pad L A v) : Fin 36000 × Fin 36000 :=
  let c := anchor (v.origin 160)
  have m : near 18000 z.val c := carrier_size z.property
  have h := abs_lt.mp m.1
  have k := abs_lt.mp m.2
  (⟨(z.val.1-c.1+18000).toNat,by omega⟩,⟨(z.val.2-c.2+18000).toNat,by omega⟩)

theorem addr_inj : Function.Injective (addr (L := L) (A := A) (v := v)) := by
  intro a b h
  have f := carrier_size a.property
  have g := carrier_size b.property
  have i := congrArg (fun z => z.1.val) h
  have j := congrArg (fun z => z.2.val) h
  simp only [addr,near,abs_lt] at f g i j
  exact Subtype.ext (Prod.ext (by omega) (by omega))

instance padFinite (L : ℕ) (A : Plans) (v : Node) : Fintype (Pad L A v) :=
  Fintype.ofInjective addr addr_inj

theorem count_tiles (L : ℕ) (A : Plans) :
    Fintype.card (Σ v : Body L, Pad L A (node v)) ≤
      (2*L*(L+1)+1)*(36000*36000) := by
  rw [Fintype.card_sigma]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    Fintype.card_le_of_injective _ (addr_inj (L := L) (A := A) (v := node v)))).trans
  simp [(counts L).1]

def base (L : ℕ) (A : Plans) (v : Node) : Pad L A v :=
  ⟨_,(carrier_connected L A v).1⟩

abbrev Edge (L : ℕ) (A : Plans) (v : Node) := Cap.Nonroot (base L A v)

private opaque storedTree (L : ℕ) (A : Plans) (v : Node) :
    {G : Cap.Links (Pad L A v) (Edge L A v) //
      G = latticeTree (base L A v) (cells L A v 18000)} := ⟨_,rfl⟩

def joints (L : ℕ) (A : Plans) (v : Node) : Cap.Links (Pad L A v) (Edge L A v) :=
  (storedTree L A v).val

theorem joints_eq (L : ℕ) (A : Plans) (v : Node) :
    joints L A v = latticeTree (base L A v) (cells L A v 18000) :=
  (storedTree L A v).property

theorem make (L : ℕ) (A : Plans) (v : Node) :
    (joints L A v).Tree ∧ ∀ e,
      step ((joints L A v).left e).val ((joints L A v).right e).val := by
  rw [joints_eq]
  exact latticeTree_ok _ _ (carrier_connected L A v)
    (fun x => cells_mem L A v x (carrier_size x.property))

def tilesOf (L : ℕ) (A : Plans) (v : Node) : Network (carrier L A v) :=
  network (joints L A v) (fun _ h => carrier_mask h) (make L A v).2

theorem selected (x y : Pad L A v) :
    (tilesOf L A v).bond x.val y.val ↔ (joints L A v).Adj x y :=
  adj_iff _ _ _ _ _

theorem selected_tree (L : ℕ) (A : Plans) (v : Node) : (joints L A v).Tree :=
  (make L A v).1

end VertexDecision.Trace
