import VertexDecision.Noncrossing
import VertexDecision.TableSize

namespace VertexDecision.Rim
open Flare

variable {V F : Type} [Fintype V] [Fintype F]
    {p q : V → V3} {s t : F → V3 → Prop} {uses : F → V → Prop} {a b : V → V → Prop}

theorem edge_from_rows (h : PolyhedralSphere s p uses a) (x y : V) :
    a x y ↔ x ≠ y ∧ ∃ f g, f ≠ g ∧ uses f x ∧ uses f y ∧ uses g x ∧ uses g y := by
  constructor
  · intro e
    obtain ⟨f,g,n,r⟩ := h.closed x y e
    have u := (r f).mpr (.inl rfl)
    exact ⟨fun eq => h.simple x (eq ▸ e), f,g,n,u.1,u.2,(r g).mpr (.inr rfl)⟩
  rintro ⟨n,f,g,m,x1,y1,x2,y2⟩
  exact (h.shared f g x y m n x1 y1 x2 y2).1

theorem edge_determined (h : PolyhedralSphere s p uses a) (k : PolyhedralSphere t q uses b) :
    a = b := funext fun x => funext fun y =>
  propext ((edge_from_rows h x y).trans (edge_from_rows k x y).symm)

end VertexDecision.Rim

namespace VertexDecision.Table
open Flare ETR

def hasNoncrossing (a : Table) := ∃ P, a.Represents P ∧ P.valid ∧
    Rim.Opens (spatial ∘ P.coord) P.uses P.adj

variable {a : Table}

theorem hasNoncrossing.unfolds (h : a.hasNoncrossing) : a.unfolds := by
  obtain ⟨P,r,_,d,hd,_⟩ := h
  exact r.iff.mpr ⟨d,hd⟩

theorem hasNoncrossing.valid (h : a.hasNoncrossing) : a.valid := by
  obtain ⟨P,r,v,_⟩ := h
  exact ⟨P,r,v⟩

variable {F N : Type} [Fintype F] [Fintype N] [DecidableEq F] [DecidableEq N]
    (fs : List F) (vs : List N) (x : N → Point) (row : F → List N)
    {adj : N → N → Prop}

theorem write_opens (fAll : ∀ i, i ∈ fs) (vAll : ∀ i, i ∈ vs)
    (fd : fs.Nodup) (vd : vs.Nodup) (r : ∀ i, (row i).Nodup)
    (h : PolyhedralSphere (FaceOn (spatial ∘ x) (fun i j => j ∈ row i))
      (spatial ∘ x) (fun i j => j ∈ row i) adj)
    (yes : Rim.Opens (spatial ∘ x) (fun i j => j ∈ row i) adj) :
    (write fs vs x row).hasNoncrossing := by
  let P : Instance := ⟨N,F,inferInstance,inferInstance,x,fun i j => j ∈ row i,adj⟩
  let f : Scan.Listing F := ⟨fs,fAll⟩
  let v : Scan.Listing N := ⟨vs,vAll⟩
  have a : P.valid := h
  have b : 0 < Fintype.card F := Fintype.card_pos_iff.mpr a.face
  have d : 0 < Fintype.card N := lt_of_lt_of_le (by decide : 0 < 4) a.size
  have ef : f.unique = fs := List.dedup_eq_self.mpr fd
  have ev : v.unique = vs := List.dedup_eq_self.mpr vd
  have out := indexed x row f v b d
  rw [ef,ev] at out
  refine ⟨P,?_,a,yes⟩
  have fl : (write fs vs x row).rows.length = Fintype.card F :=
    (List.length_map _).trans ((congrArg List.length ef.symm).trans f.length)
  have vl : (write fs vs x row).coordinates.length = Fintype.card N :=
    (List.length_map _).trans ((congrArg List.length ev.symm).trans v.length)
  unfold Represents
  rw [fl,vl]
  refine ⟨_,out,⟨⟨f.names.symm,v.names.symm,fun _ => rfl,?_,?_⟩⟩⟩
  · intro i j
    change j ∈ (row (f.names.symm i)).map v.names ↔ v.names.symm j ∈ row (f.names.symm i)
    rw [List.mem_map]
    exact ⟨by rintro ⟨z,m,rfl⟩; simpa using m,fun h => ⟨_,h,v.names.apply_symm_apply _⟩⟩
  · intro i
    exact (List.length_map v.names).trans (row_length _ (r _))

end VertexDecision.Table

namespace VertexDecision.DiskSection.Alg.Data
open Flare ETR

variable {A B D E F : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D]
    [DecidableEq E] [DecidableEq F] [Fintype (Site A B D)] [Fintype (Tile F D)]
    {a : Data A B D E F} {vs : List (A ⊕ B)} {task : Prop} {bits : ℕ}
    {p : Site A B D → V3} {s : Tile F D → V3 → Prop}
    {adj : Site A B D → Site A B D → Prop}

theorem Result.open_from (h : a.Result vs task bits)
    (old : PolyhedralSphere s p (fun i j => j ∈ a.outputRow i) adj)
    (yes : task → Rim.Opens (spatial ∘ a.outputPoint (a.names vs))
      (fun i j => j ∈ a.outputRow i) adj) :
    task ↔ (a.serialize vs).hasNoncrossing := by
  refine ⟨fun u => ?_,fun w => h.describe.iff.mpr w.unfolds⟩
  obtain ⟨b,e⟩ := h.correct
  have eq : b = adj := Rim.edge_determined e.1 old
  subst b
  exact Table.write_opens _ _ _ _ h.faces h.vertices a.tiles_once (a.names_once vs)
    h.rows e.1 (yes u)

end VertexDecision.DiskSection.Alg.Data
