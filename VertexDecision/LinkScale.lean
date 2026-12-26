import VertexDecision.CoreLinkOrder
import VertexDecision.Integer

noncomputable section
namespace VertexDecision.LinkGuard
open Flare Cap Cap.Outline

variable {F V : Type} {a : ℝ} {p : V → V3} {u : F → V → Prop}

theorem shrink (h : 0 < a) (d : Development (FaceOn (Dilation.mul a p) u)) :
    ∃ g : Development (FaceOn p u),
      g.retained = d.retained ∧
      ∀ f x, g.place f x = a⁻¹ • d.place f (a • x) := by
  let v : F → V3 → V2 := fun f x => a⁻¹ • d.place f (a • x)
  refine ⟨⟨v,?_,?_,d.retained,?_⟩,rfl,fun _ _ => rfl⟩
  · intro f x y hx hy
    have e := d.rigid f (a • x) (a • y) ((Dilation.face h f x).mpr hx)
      ((Dilation.face h f y).mpr hy)
    rw [show v f x - v f y = a⁻¹ • (d.place f (a • x) - d.place f (a • y)) from
      (smul_sub _ _ _).symm]
    rw [← smul_sub] at e
    generalize d.place f (a • x) - d.place f (a • y) = z at e ⊢
    simp only [sq2,sq3,dot2,dot3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e ⊢
    field_simp
    linear_combination e
  · intro f g ne
    apply (separation_iff _ _).mpr
    rcases (separation_iff _ _).mp (d.apart _ _ ne) with ⟨n,t,k,w⟩|⟨n,t,k,w⟩|⟨n,t,k,l,r⟩
    · refine .inl ⟨n,a⁻¹*t,k,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      unfold v
      rw [Dilation.product,w _ ⟨_,(Dilation.face h f x).mpr hx,rfl⟩]
    · refine .inr (.inl ⟨n,a⁻¹*t,k,?_⟩)
      rintro _ ⟨x,hx,rfl⟩
      unfold v
      rw [Dilation.product,w _ ⟨_,(Dilation.face h g x).mpr hx,rfl⟩]
    · refine .inr (.inr ⟨n,a⁻¹*t,k,?_,?_⟩)
      · rintro _ ⟨x,hx,rfl⟩
        unfold v
        rw [Dilation.product]
        exact mul_le_mul_of_nonneg_left (l _ ⟨_,(Dilation.face h f x).mpr hx,rfl⟩) (by positivity)
      · rintro _ ⟨x,hx,rfl⟩
        unfold v
        rw [Dilation.product]
        exact mul_le_mul_of_nonneg_left (r _ ⟨_,(Dilation.face h g x).mpr hx,rfl⟩) (by positivity)
  · intro f g keep
    obtain ⟨x,fx,gx,same⟩ := d.contact f g keep
    obtain ⟨i,m,rfl⟩ := fx
    exact ⟨_,⟨i,m,rfl⟩,(Dilation.face h g (p i)).mp gx,congrArg (a⁻¹ • ·) same⟩

variable {U T P B : Type} {r : T} {sel : Nonroot r → Fin 3}

def CoreSafe (sel : Nonroot r → Fin 3) (p : SurfaceV V P B sel → V3)
    (uses : IndexF U P sel → SurfaceV V P B sel → Prop) : Prop :=
  ∀ d : Development (FaceOn p uses), d.connected → RimOnly (p ∘ original sel) d

variable {q : SurfaceV V P B sel → V3}
    {uses : IndexF U P sel → SurfaceV V P B sel → Prop}

theorem CoreSafe.bottom (ok : CoreSafe sel q uses)
    (d : Development (FaceOn q uses)) (conn : d.connected)
    (x : B) : NoFour d (q (.inr x)) :=
  (ok d conn).bottom x

theorem CoreSafe.roof (ok : CoreSafe sel q uses)
    (d : Development (FaceOn q uses)) (conn : d.connected)
    (x : V) : NoFour d (q (.inl (.inl (.inl x)))) :=
  (ok d conn).roof x

theorem CoreSafe.original (ok : CoreSafe sel q uses)
    (d : Development (FaceOn q uses)) (conn : d.connected)
    (x : CoreV V P B sel) (f : Fin 4 ↪ IndexF U P sel)
    (i j : CoreF U P sel) (first : f 0 = .inl i) (other : f 2 = .inl j) :
    ¬FourAt d (q (Outline.original sel x)) f :=
  (ok d conn).core x f i j first other

theorem CoreSafe.rim (ok : CoreSafe sel q uses)
    (d : Development (FaceOn q uses)) (conn : d.connected)
    (i : UnitDisk P sel) (j : Fin 3) (f : Fin 4 ↪ IndexF U P sel)
    (e : FourAt d (q (Outline.original sel (socket sel i j))) f) :
    Lateral i (f 0) (f 2) ∧ Lateral i (f 1) (f 3) := by
  obtain ⟨k,_,g,t⟩ := ok d conn (socket sel i j) f e
  have s : i = k := (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj g))).2
  exact s.symm ▸ t

theorem CoreSafe.scaled (ok : CoreSafe sel q uses) (h : 0 < a) :
    CoreSafe sel (Dilation.mul a q) uses := by
  intro d conn x f u
  obtain ⟨g,kept,e⟩ := shrink h d
  have gc : g.connected := by
    unfold Development.connected
    rw [kept]
    exact conn
  let p := q (Outline.original sel x)
  have pair {i j} (h' : PairAt d (a • p) i j) : PairAt g p i j := by
    refine ⟨h'.1,(Dilation.face h i p).mp h'.2.1,(Dilation.face h j p).mp h'.2.2.1,?_⟩
    rw [e,e,h'.2.2.2]
  exact ok g gc x f ⟨pair u.1,pair u.2⟩

theorem CoreSafe.integer [Fintype (SurfaceV V P B sel)]
    (t : Dilation.Input (SurfaceV V P B sel))
    (ok : CoreSafe sel (Dilation.positions t) uses) :
    CoreSafe sel (ETR.spatial ∘ Dilation.integer t (Dilation.common t)) uses := by
  rw [Dilation.cleared]
  exact ok.scaled (by exact_mod_cast Dilation.positive t)

end VertexDecision.LinkGuard
