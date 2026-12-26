import VertexDecision.DiskShortStrictOrder

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare StrictTree DiskStrict Branches

variable {c : Profile} {t : ℝ} {W : V3} {o i : Index} {z : V2}

namespace Path

private theorem all_parts (s : Piece) (k : Fin 4) : closed s k ⊆ s.full := by
  intro x h
  rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with
    rfl|rfl|rfl|rfl
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inl h)
  exact .inr (.inr h)

private theorem early (s : Piece) (k : Fin 4) (e : k ≠ 3) : closed s k ⊆ s.before := by
  intro x h
  rcases (by decide : ∀ k : Fin 4, k ≠ 3 → k = 0 ∨ k = 1 ∨ k = 2) k e with rfl|rfl|rfl
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  exact .inr h

private theorem late (s : Piece) (k : Fin 4) (e : k ≠ 0) : closed s k ⊆ s.after := by
  intro x h
  rcases (by decide : ∀ k : Fin 4, k ≠ 0 → k = 1 ∨ k = 2 ∨ k = 3) k e with rfl|rfl|rfl
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  exact .inr h

variable (s : Path c t W o z)

def body (u : Slot) := closed (s.part u.1) u.2
def pinIn (o : Index) (u : Slot) := firstPin (beginAt o u.1.val) u.2
def pinOut (o : Index) (u : Slot) := lastPin (beginAt o u.1.val) u.2
def xyIn (u : Slot) := firstPos (s.part u.1) u.2
def xyOut (u : Slot) := lastPos (s.part u.1) u.2

theorem meetings {u v : Slot} (e : no u + 1 = no v) :
    pinOut o u = pinIn o v ∧ s.xyOut u = s.xyIn v ∧
      s.body u ∩ s.body v = {s.xyOut u} := by
  obtain ⟨i,k⟩ := u
  obtain ⟨j,l⟩ := v
  change 4*i.val + k.val + 1 = 4*j.val + l.val at e
  by_cases h : i = j
  · subst j
    have alt : (k=0 ∧ l=1) ∨ (k=1 ∧ l=2) ∨ (k=2 ∧ l=3) := by omega
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,(s.part i).path.left⟩
    · exact ⟨rfl,rfl,(s.part i).path.tip⟩
    exact ⟨rfl,rfl,(s.part i).path.right⟩
  have step : i.val+1 = j.val := by omega
  obtain ⟨rfl,rfl⟩ : k = 3 ∧ l = 0 := by omega
  have q := s.steps step
  exact ⟨congrArg band q.1,s.link i j step,q.2.2.1⟩

theorem apart {u v : Slot} (e : no u + 1 < no v) : Disjoint (s.body u) (s.body v) := by
  obtain ⟨i,k⟩ := u
  obtain ⟨j,l⟩ := v
  change 4*i.val + k.val + 1 < 4*j.val + l.val at e
  change Disjoint (closed (s.part i) k) (closed (s.part j) l)
  by_cases h : i = j
  · subst j
    have alt : (k=0 ∧ l=2) ∨ (k=0 ∧ l=3) ∨ (k=1 ∧ l=3) := by omega
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (s.part i).path.early
    · exact (s.part i).path.outer
    exact (s.part i).path.late
  by_cases step : i.val+1 = j.val
  · have q := (s.steps step).2.2.2
    by_cases r : k = 3
    · exact q.2.mono (all_parts _ _) (late _ _ (by omega))
    exact q.1.mono (early _ _ r) (all_parts _ _)
  exact (s.gap i j (by omega)).mono (all_parts _ _) (all_parts _ _)

end Path
end VertexDecision.DiskSection.ShortBand.Profile
