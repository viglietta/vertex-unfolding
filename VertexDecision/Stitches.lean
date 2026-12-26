import VertexDecision.KeptOrder

noncomputable section
namespace VertexDecision.DiskSection.Stitches
open Flare Cap Cap.Links DiskMap Branches Relation
open scoped Classical

variable {U D E : Type} {G : Links D E} {walls : Shell.Core U E → V3 → Prop}
  {s : E} {b : Batch D} {r : Seats G} {rim : D → Fin 3 → V3}
  {d : Development (initial walls s)}

local notation "F" => Shell.All U E D Panel

def base (s : E) : Start U → Shell.Core U E
  | .inl u => .inl u
  | .inr false => Shell.firstWall
  | .inr true => Shell.filler s

theorem base_eq (i : Start U) : walls (base s i) = initial walls s i := by
  rcases i with _|(_|_) <;> rfl

inductive Joint (b : Batch D) (r : Seats G) (rim : D → Fin 3 → V3)
    (d : Development (initial walls s)) : V3 → F → F → Prop
  | old (i j : Start U) (p : V3) (a : initial walls s i p) (c : initial walls s j p)
      (e : d.place i p = d.place j p) : Joint b r rim d p (.inl (base s i)) (.inl (base s j))
  | port (z : D) (k : Fin 3) (f g : F) (e : r.pair s b z k f g) :
      Joint b r rim d (rim z k) f g
  | edge (z : D) (i : Index) (p : V3) (e : p = b.low z i ∨ p = b.high z i) :
      Joint b r rim d p (.inr (z,side i)) (.inr (z,cap i))
  | crown (z : D) (i : Index) :
      Joint b r rim d (b.W z) (.inr (z,cap i)) (.inr (z,cap 0))

def Step (b : Batch D) (r : Seats G) (rim : D → Fin 3 → V3)
    (d : Development (initial walls s)) (f g : F) :=
  ∃ p, Joint b r rim d p f g ∨ Joint b r rim d p g f

theorem connected (tree : G.Connected) (conn : d.connected) (x y : F) :
    ReflTransGen (Step b r rim d) x y := by
  let c (z : F) := ReflTransGen (Step b r rim d) x z
  have eq {f g p} (e : Joint b r rim d p f g) : c f = c g :=
    propext ⟨fun t => t.tail ⟨p,.inl e⟩,fun t => t.tail ⟨p,.inr e⟩⟩
  have init (i j : Start U) : c (.inl (base s i)) = c (.inl (base s j)) := by
    induction conn i j with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨p,a,m,w⟩ := d.contact _ _ e
      exact ih.trans (eq (.old _ _ p a m w))
  let center (z : D) := c (.inr (z,cap 0))
  have disk (z : D) (i : Panel) : c (.inr (z,i)) = center z := by
    rcases i with ⟨_|_,j⟩
    · exact (eq (.edge z j (b.low z j) (.inl rfl))).trans (eq (.crown z j))
    exact eq (.crown z j)
  have port (u : End E) : c (.inl (Seats.exterior s u)) = center (G.port u) :=
    (eq (.port _ _ _ _ (r.chosen s b u))).trans (disk _ _)
  have across (e : E) : center (G.left e) = center (G.right e) := by
    have p := port (e,false)
    have q := port (e,true)
    by_cases h : e = s
    · subst e
      simp only [Seats.exterior,ite_true,Prod.mk.injEq,Bool.true_eq_false,and_false,ite_false] at p q
      exact p.symm.trans ((init (.inr false) (.inr true)).trans q)
    simp only [Seats.exterior,Prod.mk.injEq,h,false_and,ite_false] at p q
    exact p.symm.trans q
  have all (a z : D) : center a = center z := by
    induction tree a z with
    | refl => rfl
    | tail _ e ih =>
      rcases e with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ih.trans (across i)
      exact ih.trans (across i).symm
  have one (v : F) : c v = center (G.left s) := by
    have first : c (.inl Shell.firstWall) = center (G.left s) := by
      have q := port (s,false)
      simp only [Seats.exterior,ite_true] at q
      exact q
    rcases v with (u|(_|e))|⟨z,i⟩
    · exact (init (.inl u) (.inr false)).trans first
    · exact first
    · have q := port (e,true)
      simp only [Seats.exterior,Prod.mk.injEq,Bool.true_eq_false,and_false,ite_false] at q
      exact q.trans (all _ _)
    exact (disk z i).trans (all _ _)
  exact ((one x).trans (one y).symm).mp (show c x from .refl)

end VertexDecision.DiskSection.Stitches
