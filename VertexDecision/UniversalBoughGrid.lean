import VertexDecision.UniversalBoughPath

noncomputable section
namespace VertexDecision.Universal.Bough
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Site)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v w : Distance.Block Q} {e : Rail u h Q} {p q : Pt}

def Gap (p : Pt) (U : Pt → Prop) := ∃ q, step p q ∧ ¬ U q

theorem zigzag {U : Pt → Prop} (ok : ∀ q, U q → step p q)
    (a : U (p.1+1,p.2) → U (p.1-1,p.2) → ¬ U (p.1,p.2+1) ∧ ¬ U (p.1,p.2-1))
    (b : U (p.1,p.2+1) → U (p.1,p.2-1) → ¬ U (p.1+1,p.2) ∧ ¬ U (p.1-1,p.2)) :
    Thin U := by
  have pick {x y : Pt} (f : ¬ (U x ∧ U y)) :
      ∃ z, (U x → x = z) ∧ (U y → y = z) := by
    by_cases h : U x
    · exact ⟨x,fun _ => rfl,fun k => (f ⟨h,k⟩).elim⟩
    exact ⟨y,fun k => (h k).elim,fun _ => rfl⟩
  by_cases r : U (p.1+1,p.2) ∧ U (p.1-1,p.2)
  · refine ⟨(p.1+1,p.2),(p.1-1,p.2),fun q g => ?_⟩
    have t := Trunk.near_iff.mpr (ok q g)
    simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at t
    exact t.elim (fun e => ((a r.1 r.2).2 (e ▸ g)).elim)
      (fun z => z.imp_right fun h => h.resolve_left fun e => (a r.1 r.2).1 (e ▸ g))
  by_cases s : U (p.1,p.2+1) ∧ U (p.1,p.2-1)
  · refine ⟨(p.1,p.2-1),(p.1,p.2+1),fun q g => ?_⟩
    have t := Trunk.near_iff.mpr (ok q g)
    simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact ((b s.1 s.2).1 g).elim
    · exact .inr rfl
    exact ((b s.1 s.2).2 g).elim
  obtain ⟨x,e,w⟩ := pick r
  obtain ⟨y,n,s⟩ := pick s
  refine ⟨x,y,fun q g => ?_⟩
  have t := Trunk.near_iff.mpr (ok q g)
  simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl
  · exact .inr (s g)
  · exact .inl (e g)
  · exact .inr (n g)
  exact .inl (w g)

theorem room {U : Pt → Prop} {a b c : Pt} (g : ∀ q, U q → q = a ∨ q = b ∨ q = c) :
    Gap p U := by
  by_contra h
  have f (q : Pt) (s : step p q) : q = a ∨ q = b ∨ q = c := g q (by
    by_contra v
    exact h ⟨q,s,v⟩)
  have i := f (p.1+1,p.2) (by simp [step])
  have j := f (p.1-1,p.2) (by simp [step])
  have k := f (p.1,p.2+1) (by simp [step])
  have l := f (p.1,p.2-1) (by simp [step])
  simp only [Prod.ext_iff] at i j k l
  omega

theorem path {g : GridPieces (n+3*m)} (k : Trunk.sides (Trunk.mouths Q) g q) :
    step (Trunk.place g) q ∧ mask q.1 q.2 := by
  rcases k with f|⟨t,rfl,rfl⟩
  · have b := ((tilesOf _ _ _).at_site _ _ f).2
    exact ⟨b.2,carrier_mask b.1⟩
  exact ⟨Trunk.back (t.port.next 45),t.port.eligible⟩

theorem narrow_grid {g : GridPieces (n+3*m)} (k : even (Trunk.place g)) :
    Thin (Trunk.sides (Trunk.mouths Q) g) := by
  have a : mask (Trunk.place g).1 (Trunk.place g).2 := carrier_mask g.2.property
  apply zigzag (p:=Trunk.place g) (fun _ h => (path h).1)
  · intro s t
    have b := no_three_x a k (path s).2 (path t).2
    exact ⟨fun e => b.1 (path e).2,fun e => b.2 (path e).2⟩
  intro s t
  have b := no_three_y a k (path s).2 (path t).2
  exact ⟨fun e => b.1 (path e).2,fun e => b.2 (path e).2⟩

theorem space (g : GridPieces (n+3*m)) :
    Gap (Trunk.place g) (Trunk.sides (Trunk.mouths Q) g) := by
  let p := Trunk.place g
  have a : mask p.1 p.2 := carrier_mask g.2.property
  by_contra d
  have f (q : Pt) (s : step p q) : mask q.1 q.2 := (path (Q:=Q) (g:=g) (q:=q) (by
    by_contra v
    exact d ⟨q,s,v⟩)).2
  exact no_four a (f (p.1+1,p.2) (by simp [step])) (f (p.1-1,p.2) (by simp [step]))
    (f (p.1,p.2+1) (by simp [step])) (f (p.1,p.2-1) (by simp [step]))

def Mark : Distance.Block Q → Prop
  | .inl g => ¬ even (Trunk.place g)
  | .inr s => Third s

theorem narrow (h : 0 < u) (k : ¬ Mark v) : Thin (Block.dirs u h v) := by
  cases v with
  | inl g => exact narrow_grid (not_not.mp k)
  | inr s => exact narrow_wire k

theorem gap (h : 0 < u) (v : Distance.Block Q) :
    Gap (Block.cell v) (Block.dirs u h v) := by
  cases v with
  | inl g => exact space g
  | inr s =>
    apply room (a:=Wire.fromAt s) (b:=forward s) (c:=forked s)
    intro q g
    exact (outs g).imp_right (Or.imp_right And.right)

end VertexDecision.Universal.Bough

