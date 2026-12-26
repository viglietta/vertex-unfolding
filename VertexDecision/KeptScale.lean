import VertexDecision.TrialReduce

noncomputable section
namespace VertexDecision.Dilation
open Flare DiskSection

variable {V F : Type} {p : V → V3} {uses : F → V → Prop} {a : ℝ}

def transport (a : ℝ) (d : Development (FaceOn p uses)) (f : F) (x : V3) :=
  a • d.place f (a⁻¹ • x)

theorem transport_at (h : 0 < a) (d : Development (FaceOn p uses)) (f : F) (x : V3) :
    transport a d f (a • x) = a • d.place f x := by
  rw [transport,inv_smul_smul₀ h.ne']

def carry (h : 0 < a) (d : Development (FaceOn p uses)) :
    Development (FaceOn (mul a p) uses) where
  place := transport a d
  rigid := by
    rintro f _ _ ⟨i,u,rfl⟩ ⟨j,v,rfl⟩
    have e := d.rigid f (p i) (p j) ⟨i,u,rfl⟩ ⟨j,v,rfl⟩
    rw [mul,mul,transport_at h,transport_at h]
    simp only [sq2,sq3,dot2,dot3,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e ⊢
    linear_combination a^2 * e
  apart := by
    intro f g ne
    have sep := (separation_iff _ _).mp (d.apart _ _ ne)
    apply (separation_iff _ _).mpr
    rcases sep with ⟨u,t,nz,e⟩|⟨u,t,nz,e⟩|⟨u,t,nz,left,right⟩
    · refine .inl ⟨u,a*t,nz,?_⟩
      rintro _ ⟨_,⟨i,m,rfl⟩,rfl⟩
      rw [mul,transport_at h,product,e _ ⟨_,⟨i,m,rfl⟩,rfl⟩]
    · refine .inr (.inl ⟨u,a*t,nz,?_⟩)
      rintro _ ⟨_,⟨i,m,rfl⟩,rfl⟩
      rw [mul,transport_at h,product,e _ ⟨_,⟨i,m,rfl⟩,rfl⟩]
    · refine .inr (.inr ⟨u,a*t,nz,?_,?_⟩)
      · rintro _ ⟨_,⟨i,m,rfl⟩,rfl⟩
        rw [mul,transport_at h,product]
        exact mul_le_mul_of_nonneg_left (left _ ⟨_,⟨i,m,rfl⟩,rfl⟩) h.le
      · rintro _ ⟨_,⟨i,m,rfl⟩,rfl⟩
        rw [mul,transport_at h,product]
        exact mul_le_mul_of_nonneg_left (right _ ⟨_,⟨i,m,rfl⟩,rfl⟩) h.le
  retained := d.retained
  contact := by
    intro f g k
    obtain ⟨x,i,j,e⟩ := d.contact _ _ k
    exact ⟨a • x,(face h _ _).mpr i,(face h _ _).mpr j,by rw [transport_at h,transport_at h,e]⟩

theorem carry_connected (h : 0 < a) (d : Development (FaceOn p uses)) :
    (carry h d).connected ↔ d.connected := Iff.rfl

theorem carry_eq (h : 0 < a) (d : Development (FaceOn p uses)) (i j : V) (f g : F) :
    (carry h d).place f (mul a p i) = (carry h d).place g (mul a p j) ↔
    d.place f (p i) = d.place g (p j) := by
  change transport a d f (a • p i) = transport a d g (a • p j) ↔ _
  rw [transport_at h,transport_at h]
  exact (smul_right_injective V2 h.ne').eq_iff

def coincidences (d : Development (FaceOn p uses)) (i : V) (f g : F) : Prop :=
  uses f i ∧ uses g i ∧ d.place f (p i) = d.place g (p i)

theorem carry_coincidences (h : 0 < a) (d : Development (FaceOn p uses)) :
    coincidences (carry h d) = coincidences d := by
  funext i f g
  rw [coincidences,coincidences,carry_eq]

def realizes (p : V → V3) (uses : F → V → Prop) (law : (V → F → F → Prop) → Prop) :=
  ∃ d : Development (FaceOn p uses), d.connected ∧ law (coincidences d)

theorem carries_law (h : 0 < a) {law : (V → F → F → Prop) → Prop} :
    realizes p uses law → realizes (mul a p) uses law := by
  rintro ⟨d,c,t⟩
  exact ⟨carry h d,c,by rwa [carry_coincidences]⟩

theorem same_law (h : 0 < a) (p : V → V3) (uses : F → V → Prop)
    (law : (V → F → F → Prop) → Prop) :
    realizes p uses law ↔ realizes (mul a p) uses law := by
  refine ⟨carries_law h,fun d => ?_⟩
  have e := carries_law (inv_pos.mpr h) d
  rwa [show mul a⁻¹ (mul a p) = p from funext fun _ => inv_smul_smul₀ h.ne' _] at e

variable [Fintype V]

theorem integer_law (p : Input V) (uses : F → V → Prop)
    (law : (V → F → F → Prop) → Prop) :
    realizes (positions p) uses law ↔ realizes (ETR.spatial ∘ integer p (common p)) uses law := by
  rw [cleared]
  exact same_law (by exact_mod_cast positive p) _ _ _

theorem outputInt_law (x : V → Alg.P) {vs : List V} (once : vs.Nodup) (all : ∀ v, v ∈ vs)
    (uses : F → V → Prop) (law : (V → F → F → Prop) → Prop) :
    realizes (Alg.embed ∘ x) uses law ↔ realizes (ETR.spatial ∘ Alg.outputInt x vs) uses law := by
  rw [Alg.outputInt_eq x once all,← Alg.encode_real]
  exact integer_law _ _ _

end VertexDecision.Dilation
