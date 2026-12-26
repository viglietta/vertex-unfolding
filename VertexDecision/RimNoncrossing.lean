import VertexDecision.RimDispatch

noncomputable section
namespace VertexDecision.DiskSection.Seats

open Flare Cap Cap.Links DiskMap
open scoped Classical

variable {U D E : Type} {G : Links D E} {r : Seats G}
variable {s : E} {M q t : ℝ} {rank : D → ℝ} {b : Batch D}
    {K : Subfield ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3}

abbrev Reading (U E D : Type) := D → Fin 3 → Shell.All U E D Panel → ℕ

def seatFace (b : Batch D) (d : D) (k : Fin 3) (i : Fin 8) : Shell.All U E D Panel :=
  .inr (d,side (reserve ((b.sort d).symm k) i))

def priority (r : Seats G) (s : E) (ρ : Reading U E D) (u : End E) :=
  ρ (G.port u) (r.atRim u) (.inl (exterior s u))

structure CutRanks (b : Batch D) (ρ : Reading U E D) : Prop where
  increasing : ∀ d k, StrictMono (fun i => ρ d k (seatFace b d k i))
  following : ∀ d k i f, ρ d k (seatFace b d k i) < ρ d k (.inl f)

def interlace (a b c d : ℕ) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

def pair (r : Seats G) (s : E) (b : Batch D) (d : D) (k : Fin 3)
    (f g : Shell.All U E D Panel) : Prop :=
  ∃ u : End E, G.port u = d ∧ r.atRim u = k ∧
    ((f = seatFace b d k (r.num u) ∧ g = .inl (exterior s u)) ∨
     (g = seatFace b d k (r.num u) ∧ f = .inl (exterior s u)))

theorem symmetric {f g : Shell.All U E D Panel} {d : D} {k : Fin 3}
    (e : r.pair s b d k f g) : r.pair s b d k g f := by
  obtain ⟨u,p,a,h⟩ := e
  exact ⟨u,p,a,h.symm⟩

theorem chosen (r : Seats G) (s : E) (b : Batch D) (u : End E) :
    r.pair s b (G.port u) (r.atRim u) (.inl (exterior (U := U) s u))
      (.inr (G.port u,side (r.pick b u))) :=
  ⟨u,rfl,rfl,.inr ⟨rfl,rfl⟩⟩

def Nonalternating (r : Seats G) (s : E) (b : Batch D) (ρ : Reading U E D) :=
  ∀ d k f g p q, r.pair s b d k f g → r.pair s b d k p q →
    ¬ interlace (ρ d k f) (ρ d k g) (ρ d k p) (ρ d k q)

theorem no_alternation {ρ : Reading U E D} (cut : CutRanks b ρ)
    (nested : r.Nested (r.priority s ρ)) : r.Nonalternating s b ρ := by
  intro d k f g p q fg pq
  obtain ⟨u,ud,uk,a⟩ := fg
  obtain ⟨v,vd,vk,c⟩ := pq
  have same : r.Same u v := ⟨ud.trans vd.symm,uk.trans vk.symm⟩
  let m (x : End E) := ρ d k (seatFace b d k (r.num x))
  let n (x : End E) := ρ d k (.inl (exterior s x))
  have mn (x) : m x < n x := cut.following _ _ _ _
  have ueq : r.priority s ρ u = n u := by unfold priority; rw [ud,uk]
  have veq : r.priority s ρ v = n v := by unfold priority; rw [vd,vk]
  have rev (h : n u < n v) : m v < m u :=
    cut.increasing d k (nested u v same (by rwa [ueq,veq]))
  have rev' (h : n v < n u) : m u < m v :=
    cut.increasing d k (nested v u ⟨same.1.symm,same.2.symm⟩ (by rwa [ueq,veq]))
  have outer : min (ρ d k f) (ρ d k g) = m u ∧ max (ρ d k f) (ρ d k g) = n u := by
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨min_eq_left (mn u).le,max_eq_right (mn u).le⟩
    · exact ⟨min_eq_right (mn u).le,max_eq_left (mn u).le⟩
  have inner : min (ρ d k p) (ρ d k q) = m v ∧ max (ρ d k p) (ρ d k q) = n v := by
    rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨min_eq_left (mn v).le,max_eq_right (mn v).le⟩
    · exact ⟨min_eq_right (mn v).le,max_eq_left (mn v).le⟩
  unfold interlace
  rw [outer.1,outer.2,inner.1,inner.2]
  rintro (⟨h,_,lt⟩|⟨h,_,lt⟩)
  · exact (rev lt).not_gt h
  · exact (rev' lt).not_gt h

theorem pair_on {f g : Shell.All U E D Panel} {d : D} {k : Fin 3}
    (valid : b.Valid M q walls rim rank) (support : r.supports walls rim s M)
    (first : walls Shell.firstWall (r.point rim (s,false)))
    (last : walls (Shell.filler s) (r.point rim (s,true)))
    (e : r.pair s b d k f g) :
    b.faces walls f (rim d k) ∧ b.faces walls g (rim d k) := by
  obtain ⟨u,rfl,rfl,h⟩ := e
  have i := panel_on valid r u
  have j := exterior_on support first last u
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨i,j⟩
  · exact ⟨j,i⟩

theorem arrange (ρ : Reading U E D) (cut : CutRanks b ρ)
    (kit : Kit M q t K walls rim rank b r s) :
    ∃ a : Seats G, a.atRim = r.atRim ∧ a.point rim = r.point rim ∧
      Kit M q t K walls rim rank b a s ∧ a.Nonalternating s b ρ :=
  ⟨r.reversePlan (r.priority s ρ),rfl,rfl,kit.reordered _,no_alternation cut (r.reverse_nested _)⟩

end VertexDecision.DiskSection.Seats
