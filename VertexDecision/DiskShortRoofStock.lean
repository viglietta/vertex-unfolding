import VertexDecision.DiskShortRoofLinks

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

variable [Fintype D]

def source (m : Dock D E) (e : E) : End E :=
  (e,if m.away (e,true) then false else true)

omit [Fintype D] in
theorem sroot (m : Dock D E) : source m m.s = (m.s,false) := by
  simp [source,m.root]

theorem source_go {e : E} (ne : e ≠ m.s) : outward m (source m e) := by
  unfold source
  split
  · rename_i h
    exact ⟨ne,h⟩
  · rename_i h
    exact (direction (v:=(e,false)) ne).resolve_left (fun p => h p.2)

omit [Fintype D] in
theorem source_of (h : outward m v) : source m v.1 = v := by
  rcases v with ⟨e,b⟩
  cases b
  · have a : m.away (e,true) := h.2
    simp [source,a]
  have a : ¬ m.away (e,true) := fun z => h.1 (both z h.2)
  simp [source,a]

def target (m : Dock D E) (e : E) := m.G.port (opp (source m e))

omit [Fintype D] in
theorem target_of (h : outward m v) : target m v.1 = m.G.port (opp v) := by
  rw [target,source_of h]

theorem targets {e : E} (ne : e ≠ m.s) : entry m (target m e) = opp (source m e) :=
  at_entry (source_go ne).2

theorem target_inj {e j : E} (ne : e ≠ m.s) (nj : j ≠ m.s)
    (p : target m e = target m j) : e = j :=
  congrArg Prod.fst (((targets ne).symm.trans (congrArg _ p)).trans (targets nj))

structure Stock (m : Dock D E) (M B : ℝ) (t' : D → ℝ) (N : ℕ) where
  big : 10000 ≤ M
  base : 0 < B
  count : 2 ≤ N
  timing : m.Descending M B N t'
  slot : End E → Index
  distinct : ∀ u v, m.G.port u = m.G.port v → slot u = slot v → u = v
  jar : ∀ d, Jar M (t' d) (slot (entry m d))
  fair : ∀ v, (jar (m.G.port v)).accepts (slot v)
  wire : E → Port M B

namespace Stock
variable (s : Stock m M B t' N)

def garden : Garden m M B t' N where
  big := s.big
  base := s.base
  count := s.count
  timing := s.timing
  slot := s.slot
  distinct := s.distinct
  jar := s.jar
  fair := s.fair
  chip d := if (entry m d).1 = m.s then bare (s.jar d) s.base
    else joined (s.jar d) (s.wire (entry m d).1)
  bare_root := by
    intro u e
    have h : m.away u := by
      rcases u with ⟨i,b⟩
      change i = m.s at e
      subst i
      exact m.root b
    rw [ite_eq_left (congrArg Prod.fst (at_entry h) |>.trans e)]
    exact ⟨rfl,congrArg (s.jar _).atPin (congrArg s.slot (at_entry h))⟩

local notation "L" => s.wire m.s

def disk (d : D) := s.garden.pose L d '' (s.jar d).full
def fit (e : E) : V2 → V2 := if e = m.s then id else
  s.garden.pose L (target m e) ∘ invert (s.wire e).b (s.garden.mark (target m e))
def part (e : E) := s.fit e '' (s.wire e).area

theorem motion (e : E) : preserve (s.fit e) := by
  unfold fit
  split
  · exact preserve.ident
  exact (s.garden.intact L _).comp (invert_ok _ _)

theorem root_eq : s.part m.s = (L).area := by
  simp [part,fit]

theorem loaded {e : E} (ne : e ≠ m.s) :
    s.garden.chip (target m e) = joined (s.jar (target m e)) (s.wire e) := by
  have a : (entry m (target m e)).1 = e := congrArg Prod.fst (targets ne)
  simp only [garden,ite_eq_right (show (entry m (target m e)).1 ≠ m.s from a.trans_ne ne)]
  exact congrArg (joined (s.jar (target m e))) (congrArg s.wire a)

end Stock

end VertexDecision.DiskSection.ShortBand.Profile.Roof
