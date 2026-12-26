import Flare.Obstruction
import Flare.Unfolding

noncomputable section
namespace VertexDecision
open Flare Relation
open scoped Classical

variable {C D S : Type} {face : Face C D S → V3 → Prop}

def Bridge (L : Layout face) (c : C) :=
  ∃ a b, a ≠ b ∧ L.touches c a ∧ L.touches c b

theorem bridge_count [Fintype C] [Fintype D] (dev : Development face)
    (h : dev.connected) (H : Bounds face) (s : S) (nodes : Finset C)
    (cover : ∀ c, Bridge dev.layout c → c ∈ nodes) :
    Fintype.card D ≤ nodes.card + 1 := by
  let L := dev.layout
  let R : (↥nodes) → D → Prop := fun c => L.touches c.val
  have count : Fintype.card D ≤ Fintype.card (↥nodes) + Fintype.card Unit := by
    apply disk_count R (fun c => L.few H c.val) (fun _ => ())
    intro a b _
    have p : ReflTransGen L.joint (.inr (a,s)) (.inr (b,s)) :=
      ReflTransGen.mono dev.contact _ _ (h _ _)
    have q := disk_path L.touches L.label L.joint (L.compatible H)
      (a := a) (b := b) rfl rfl p
    clear p
    induction q with
    | refl => exact .refl
    | @tail u v _ step ih =>
      obtain ⟨c,hu,hv⟩ := step
      by_cases eq : u = v
      · exact eq ▸ ih
      · exact ih.tail ⟨⟨c,cover c ⟨u,v,eq,hu,hv⟩⟩,hu,hv⟩
  simpa using count

structure Parts (face : Face C D S → V3 → Prop) [Fintype D] where
  ordinary : Finset C
  left : C
  right : C
  root : C
  count : Fintype.card D = ordinary.card + 2
  left_out : left ∉ ordinary
  right_out : right ∉ ordinary
  distinct : left ≠ right
  root_out : root ∉ ordinary ∧ root ≠ left ∧ root ≠ right
  eligible : ∀ c d s p, face (.inl c) p → face (.inr (d,s)) p →
    c ∈ ordinary ∨ c = left ∨ c = right
  single : ∀ c, c = left ∨ c = right → ∀ d e u v p q,
    face (.inl c) p → face (.inr (d,u)) p →
    face (.inl c) q → face (.inr (e,v)) q → d = e
  uniqueRoot : ∀ c b, c = left ∨ c = right →
    b ∉ ordinary → b ≠ left → b ≠ right →
    ∀ p, face (.inl c) p → face (.inl b) p → b = root

namespace Parts
variable [Fintype D] (P : Parts face)

def plate (x : C) := x ∉ P.ordinary ∧ x ≠ P.left ∧ x ≠ P.right

def Only (L : Layout face) (x a : C) :=
  ∀ b, ¬P.plate b → L.rep b = x → b = a

def SingleTest (L : Layout face) :=
  ∀ p a, P.plate p → a ∈ P.ordinary → P.Only L (L.rep p) a → ¬ Bridge L (L.rep p)

theorem bridge_cases (L : Layout face) (x : C) (hx : Bridge L x) :
    x ∈ P.ordinary.image L.rep ∨ L.rep P.left = x ∧ L.rep P.right = x := by
  obtain ⟨d,e,ne,⟨a,s,ha,p,hpa,hpd,_⟩,⟨b,t,hb,q,hqb,hqe,_⟩⟩ := hx
  rcases P.eligible a d s p hpa hpd with ma | la
  · exact .inl (Finset.mem_image.mpr ⟨a,ma,ha⟩)
  rcases P.eligible b e t q hqb hqe with mb | lb
  · exact .inl (Finset.mem_image.mpr ⟨b,mb,hb⟩)
  have diff : a ≠ b := by
    rintro rfl
    exact ne (P.single a la d e s t p q hpa hpd hqb hqe)
  right
  rcases la with rfl|rfl <;> rcases lb with rfl|rfl <;> solve
    | exact ⟨ha,hb⟩
    | exact ⟨hb,ha⟩
    | exact (diff rfl).elim

variable [Fintype C] (dev : Development face) (h : dev.connected) (H : Bounds face) (s : S)

include h H s in
theorem saturation :
    dev.layout.rep P.left = dev.layout.rep P.right ∧
    dev.layout.rep P.left ∉ P.ordinary.image dev.layout.rep ∧
    Set.InjOn dev.layout.rep (P.ordinary : Set C) ∧
    ∀ x ∈ P.ordinary.image dev.layout.rep, Bridge dev.layout x := by
  let L := dev.layout
  let A := P.ordinary.image L.rep
  let r := L.rep P.left
  have small : A.card ≤ P.ordinary.card := Finset.card_image_le
  have missing : ∃ x, Bridge L x ∧ x ∉ A := by
    by_contra! k
    have b := bridge_count dev h H s A k
    rw [P.count] at b
    omega
  obtain ⟨x,hx,out⟩ := missing
  obtain ⟨el,er⟩ := (P.bridge_cases L x hx).resolve_left out
  have fresh : r ∉ A := fun m => out (el ▸ m)
  have all : ∀ z, Bridge L z → z ∈ insert r A := by
    intro z hz
    rcases P.bridge_cases L z hz with m|⟨u,_⟩
    · exact Finset.mem_insert_of_mem m
    · exact Finset.mem_insert.mpr (.inl u.symm)
  have lb := bridge_count dev h H s (insert r A) all
  rw [P.count, Finset.card_insert_of_notMem fresh] at lb
  have eq : A.card = P.ordinary.card := by omega
  refine ⟨el.trans er.symm,fresh,Finset.card_image_iff.mp eq,?_⟩
  intro z hz
  by_contra bad
  have m : z ∈ insert r A := Finset.mem_insert_of_mem hz
  have fewer := bridge_count dev h H s ((insert r A).erase z) (by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_,all w hw⟩
    rintro rfl
    exact bad hw)
  rw [P.count, Finset.card_erase_of_mem m, Finset.card_insert_of_notMem fresh] at fewer
  omega

omit [Fintype C] in
theorem reaches (dev : Development face) (s : S) (h : dev.connected) (p : C) :
    ∃ a, ¬ P.plate a ∧ dev.layout.rep a = dev.layout.rep p := by
  let L := dev.layout
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by
    rw [P.count]; omega)
  let stop := ∃ a, ¬ P.plate a ∧ L.rep a = L.rep p
  let active : Face C D S → Prop
    | .inl a => L.rep a = L.rep p
    | .inr _ => False
  have aux (f : Face C D S) (path : ReflTransGen L.joint (.inl p) f) :
      stop ∨ active f := by
    induction path with
    | refl => exact .inr rfl
    | @tail u v _ e ih =>
      rcases ih with done|stay
      · exact .inl done
      rcases u with a|z
      · rcases v with b|⟨i,j⟩
        · exact .inr ((L.rep_eq e).symm.trans stay)
        · obtain ⟨q,hp,hq,_⟩ := e
          refine .inl ⟨a,?_,stay⟩
          rintro ⟨na,nl,nr⟩
          exact (P.eligible a i j q hp hq).elim na (fun m => m.elim nl nr)
      · exact False.elim stay
  exact (aux (.inr (d,s)) (ReflTransGen.mono dev.contact _ _ (h _ _))).resolve_right id

include h H s in
theorem locate (test : P.SingleTest dev.layout) (p : C) (hp : P.plate p) :
    dev.layout.rep p = dev.layout.rep P.left := by
  let L := dev.layout
  obtain ⟨lr,_,inj,bridges⟩ := P.saturation dev h H s
  by_contra ne
  have ordinary (x : C) (nx : ¬ P.plate x) (e : L.rep x = L.rep p) : x ∈ P.ordinary := by
    by_contra no
    apply nx
    exact ⟨no, fun a => ne (e.symm.trans (congrArg L.rep a)),
      fun a => ne (e.symm.trans ((congrArg L.rep a).trans lr.symm))⟩
  obtain ⟨a,na,ea⟩ := P.reaches dev s h p
  have mem := ordinary a na ea
  have only : P.Only L (L.rep p) a :=
    fun b nb eb => inj (ordinary b nb eb) mem (eb.trans ea.symm)
  exact test p a hp mem only (bridges _ (Finset.mem_image.mpr ⟨a,mem,ea⟩))

def project (x : C) := if P.plate x then x else P.root

def plateStep (L : Layout face) (a b : C) :=
  P.plate a ∧ P.plate b ∧ L.step a b

omit [Fintype C] in
theorem project_step (L : Layout face) {a b : C} (na : a ∉ P.ordinary) (nb : b ∉ P.ordinary)
    (e : L.step a b) : ReflTransGen (P.plateStep L) (P.project a) (P.project b) := by
  have root (x y : C) (m : x ∉ P.ordinary) (k : ¬ P.plate x)
      (p : P.plate y) (j : L.step x y) : y = P.root := by
    obtain ⟨z,hx,hy,_⟩ := j
    refine P.uniqueRoot x y ?_ p.1 p.2.1 p.2.2 z hx hy
    by_contra! bad
    exact k ⟨m,bad⟩
  unfold project
  split <;> rename_i ha <;> split <;> rename_i hb
  · exact .single ⟨ha,hb,e⟩
  · rw [root b a nb hb ha (L.reverse e)]
  · rw [root a b na ha hb e]
  · exact .refl

include h H s in
theorem forced (test : P.SingleTest dev.layout) :
    ∀ a b, P.plate a → P.plate b → ReflTransGen (P.plateStep dev.layout) a b := by
  intro a b ha hb
  let L := dev.layout
  have ea := P.locate dev h H s test a ha
  have eb := P.locate dev h H s test b hb
  have pa : L.linked a (L.rep P.left) := ea ▸ L.rep_linked a
  have pb : L.linked b (L.rep P.left) := eb ▸ L.rep_linked b
  have path := pa.trans (L.linked_rev pb)
  have aux (x : C) (w : ReflTransGen L.step a x) :
      L.rep x = L.rep P.left ∧ ReflTransGen (P.plateStep L) (P.project a) (P.project x) := by
    have away (u : C) (m : L.rep u = L.rep P.left) : u ∉ P.ordinary :=
      fun hu => (P.saturation dev h H s).2.1 (Finset.mem_image.mpr ⟨u,hu,m⟩)
    induction w with
    | refl => exact ⟨ea,.refl⟩
    | @tail u v _ e ih =>
      have k := (L.rep_eq e).symm.trans ih.1
      exact ⟨k,ih.2.trans (P.project_step L (away u ih.1) (away v k) e)⟩
  simpa only [project,ha,hb,ite_true] using (aux b path).2

end Parts
end VertexDecision
