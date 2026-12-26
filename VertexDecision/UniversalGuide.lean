import VertexDecision.UniversalTips

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build
open VertexDecision.Array (Parallel)
open Slide (Near)

variable {F : Type} {D : Board F} {M : F → Motion} {s d : ℝ} {a b : F} {o u v : V2}

def elbow (D : Board F) (d s : ℝ) (a b : F) (o : V2) :=
  ∃ i j l r x y z w, D.joined i a ∧ D.joined j b ∧
    D.pinAt d i l o x ∧ D.pinAt d l r y z ∧ D.pinAt d r j w (second o s) ∧
    sq2 (y-x) = 2*s^4 ∧ sq2 (w-z) = 2*s^4

theorem elbow.read (e : elbow D d s a b o) (h : Study D d M) :
    ∃ t : V2, sq2 t = 2*s^4 ∧ sq2 (gap M a b o s - t) = 2*s^4 := by
  obtain ⟨i,j,l,r,x,y,z,w,i₀,j₀,k,m,n,g,f⟩ := e
  have left := h.pins k
  have right := h.pins n
  rw [h.same i₀] at left
  rw [h.same j₀] at right
  refine ⟨(M l).go y - (M a).go o,?_,?_⟩
  · rw [left,Motion.go,Lock.Plate.world_dist (M l).basis,g]
  rw [gap,sub_sub_sub_cancel_right,← right,h.pins m,Motion.go,
    Lock.Plate.world_dist (M r).basis,f]

def Guide (D : Board F) (d s : ℝ) (a b : F) (u v : V2) :=
  ((u = Slide.E ∧ v = Slide.N) ∨ (u = Slide.N ∧ v = Slide.E)) ∧
  ∃ (o c : V2) (L R : ℝ), 0 < L ∧ (6*R+4)*s ≤ 1/20 ∧ Near R (c-L • u) ∧ Near R c ∧ Near R (c+L • u) ∧
    riseTip D d s a b o ∧ key D d s a b o ∧ elbow D d s a b o ∧
    Probe D d a b (o+(c-L • u)) (o+(c-L • u)) u v ∧
    Probe D d a b (o+c) (o+c) u (-v) ∧
    Probe D d a b (o+(c+L • u)) (o+(c+L • u)) u v

theorem relative (M : F → Motion) (a b : F) (o : V2) (s : ℝ) (x : V2) :
    (M b).go (o+x)-(M a).go o = Slide.move s (gap M a b o s) (M b).u (M b).v x := by
  apply Prod.ext <;> simp [gap,second,Motion.go,Lock.Plate.world,Lock.place,Slide.move] <;> ring

theorem Guide.read (g : Guide D d s a b u v) (h : Study D d M)
    (f : Parallel (M a).go) (hs : 0 < s) (sm : s ≤ 1/10000) :
    VertexDecision.Array.tether s u v (M a).go (M b).go := by
  obtain ⟨dir,o,c,L,R,lp,smR,i,j,k,t,m,e,p,q,r⟩ := g
  obtain ⟨_,l,y⟩ := e.read h
  have tether := m.read h f hs sm t l y
  have read {x w : V2} (pr : Probe D d a b (o+x) (o+x) u w)
      (hx : Near R x) (hw : w = v ∨ w = -v) :
      Slide.Front x u w (Slide.move s (gap M a b o s) (M b).u (M b).v x) := by
    have a' := pr.read h f ((M a).go o)
    rw [relative M a b o s x,show (M a).go (o+x) - (M a).go o = x by rw [f,f]; abel] at a'
    have z := central.cardinal (tether.nearby hx smR) dir
    exact a' (.inr (by rcases hw with rfl|rfl; exact z.1; exact z.2))
  refine ⟨_,_,_,c,o,L,R,tether,
    ⟨lp,smR,i,j,k,read p i (.inl rfl),read q j (.inr rfl),read r k (.inl rfl)⟩,?_⟩
  intro x
  rw [← relative, f, f]
  abel_nf

end VertexDecision.Universal
