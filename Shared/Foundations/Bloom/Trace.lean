import Bloom.TraceProgress

namespace Bloom.Trace
variable {S X : Type} {R : S → S → Prop} {view : S → View X} {side : S → Prop}
    {entry exit ordinary : X → Prop} {change : X → X → Prop} {x y : S}
    {n m : Nat} {fee : X → X → Nat}

variable (g : Rules R view side entry exit ordinary change)
    (legal : ∀ {a}, entry a → ordinary a) (apart : ∀ {a}, entry a → exit a → False)

include g legal apart in
theorem segment
    (p : Count (restrict R (fun z => Active (view z).flag)) (meter view fee) x y n)
    (s : Progress view side entry exit ordinary change fee x m) :
    Progress view side entry exit ordinary change fee y (m+n) := by
  induction p generalizing m with
  | stay => exact s
  | step e _ ih =>
    rw [← Nat.add_assoc]
    exact ih (advance g legal apart e.1 e.2.2 s)

include g apart in
theorem stop (e : R x y) (op : Opens (view x).flag (view y).flag .P)
    (s : Progress view side entry exit ordinary change fee x n) :
    Done entry exit ordinary change fee n := by
  rcases s with prep | run | done
  · have h := (g.start apart e prep (.inr op)).1
    have p := g.other (k:=.C) e op (by decide)
    rw [h.2,h.1] at p
    contradiction
  · exact released g e run (.inl op)
  · exact done

include g legal apart in

theorem extract_count
    (folded : ∀ h, (view x).flag h = false) (flat : ∀ h, (view y).flag h = true)
    (p : Count R (meter view fee) x y n) : Done entry exit ordinary change fee n := by
  have init : admissible (view x).flag = true := by simp [admissible,folded]
  have goal : admissible (view y).flag = false := by simp [admissible,flat]
  obtain ⟨a,b,c,d,k,turn,opened,aa,p0,c0,active,closed,inner,e,op,lim⟩ :=
    last_B (R:=R) (view:=view) g.rows p init (folded .B) goal
  have v0 := g.high turn aa p0 c0 opened
  have v : (view b).flag .V = false := (g.other (k:=.V) turn opened (by decide)).trans v0
  have state : Progress view side entry exit ordinary change fee b 0 :=
    .inl ⟨active,closed,v⟩
  exact (stop g apart e op (segment g legal apart inner state)).more (by omega)

include g legal apart in
theorem extract_edits
    (folded : ∀ h, (view x).flag h = false) (flat : ∀ h, (view y).flag h = true)
    (p : Walk R x y) :
    ∃ a b, entry a ∧ Walk (Edit ordinary change) a b ∧ exit b := by
  obtain ⟨n,path⟩ := p.count (meter view (fun _ _ => 0))
  obtain ⟨a,b,_,en,walk,out,_⟩ := extract_count g legal apart folded flat path
  exact ⟨a,b,en,walk.walk,out⟩

end Bloom.Trace
