import VertexDecision.TrialRows

namespace VertexDecision.DiskSection.Alg.Data
open DiskMap

variable {A B D E F : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq F]
variable (b : Data A B D E F)

def indices : List (Option Index) := none :: (List.finRange 28).map some
def panels : List Panel := [true,false].flatMap (fun z => (List.finRange 28).map (z,·))

def names (vs : List (A ⊕ B)) : List (Site A B D) :=
  (vs.map keep ++ b.net.nodes.flatMap (fun d => indices.map
    (fun i => (.inl (.inr (d,i)) : Site A B D)))).dedup

def tiles : List (Tile F D) :=
  (b.faces.map Sum.inl ++ b.net.nodes.flatMap (fun d => panels.map
    (fun g => (.inr (d,g) : Tile F D)))).dedup

omit [DecidableEq F] in
theorem names_all {vs : List (A ⊕ B)} (all : ∀ x, x ∈ vs) (h : b.net.Complete) :
    ∀ x, x ∈ b.names vs := by
  intro x
  rw [names,List.mem_dedup,List.mem_append]
  rcases x with (x|⟨d,i⟩)|x
  · exact .inl (List.mem_map.mpr ⟨.inl x,all _,rfl⟩)
  · refine .inr (List.mem_flatMap.mpr ⟨d,h.all d,List.mem_map.mpr ⟨i,?_,rfl⟩⟩)
    cases i <;> simp [indices]
  · exact .inl (List.mem_map.mpr ⟨.inr x,all _,rfl⟩)

omit [DecidableEq A] [DecidableEq B] in
theorem tiles_all (all : ∀ f, f ∈ b.faces) (h : b.net.Complete) :
    ∀ f, f ∈ b.tiles := by
  intro f
  rw [tiles,List.mem_dedup,List.mem_append]
  rcases f with f|⟨d,g⟩
  · exact .inl (List.mem_map.mpr ⟨f,all _,rfl⟩)
  · refine .inr (List.mem_flatMap.mpr ⟨d,h.all d,List.mem_map.mpr ⟨g,?_,rfl⟩⟩)
    rcases g with ⟨_|_,i⟩ <;> simp [panels]

omit [DecidableEq F] in
theorem names_once (vs : List (A ⊕ B)) : (b.names vs).Nodup := List.nodup_dedup _

omit [DecidableEq A] [DecidableEq B] in
theorem tiles_once : b.tiles.Nodup := List.nodup_dedup _

variable [DecidableEq E]

def writePoints (vs : List (A ⊕ B)) :=
  let out := b.names vs
  let coords := b.outputPoint out
  out.map (fun x => (x,coords x))

def writeRows := b.tiles.map (fun f => (f,b.outputRow f))

omit [DecidableEq F] in
theorem wrote_points {vs : List (A ⊕ B)} (all : ∀ x, x ∈ vs) (h : b.net.Complete) (x y) :
    (x,y) ∈ b.writePoints vs ↔ b.outputPoint (b.names vs) x = y := by
  simp [writePoints,b.names_all all h]

omit [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem wrote_rows (all : ∀ x, x ∈ b.faces) (h : b.net.Complete) (f r) :
    (f,r) ∈ b.writeRows ↔ b.outputRow f = r := by
  simp [writeRows,b.tiles_all all h]

end VertexDecision.DiskSection.Alg.Data
