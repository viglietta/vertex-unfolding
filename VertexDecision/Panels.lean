import VertexDecision.Roof

noncomputable section
namespace VertexDecision.Cap
open scoped Classical

variable {V T P : Type}

def Triangle.asks (τ : Triangle V T P) (h : High T P) := τ.a = h ∨ τ.b = h

namespace Outline

variable (L : Outline V T P) (special : P)

def start : Option P → Raw T P
  | none => .inr (.inr (0,true,special))
  | some p => .inr (.inr (0,false,p))

def extra (s : Side T) : Raw T P :=
  if h : L.mate s = s then start special (Classical.choose ((L.fixed s).mp h))
  else .inr (.inl (L.mate s))

theorem extra_wall (w : Option P) : L.extra special (L.wall w) = start special w := by
  let e := (L.fixed _).mp (L.anchored w)
  have h : Classical.choose e = w := L.wall_injective (Classical.choose_spec e)
  rw [extra,dite_eq_left (L.anchored w)]
  exact congrArg (start special) h

def after (b : Bool) (p : P) : Raw T P :=
  if b = false ∧ p ≠ special then .inr (.inr (0,true,p))
  else .inr (.inl (L.wall (host special b p)))

theorem after_exit (w : Option P) :
    L.after special (last special w).1 (last special w).2 = .inr (.inl (L.wall w)) := by
  unfold after
  rw [host_last]
  cases w with
  | none => simp [last]
  | some p => by_cases h : p = special <;> simp [last,h]

def around (b : Bool) (p : P) : Fin 3 → Finset (Raw T P)
  | 0 => {.inr (.inr (0,b,p)),.inr (.inr (1,b,p))}
  | 1 => {.inr (.inr (1,b,p)),.inr (.inr (2,b,p))}
  | 2 => {.inr (.inr (2,b,p)),L.after special b p}

def guide : High T P → Finset (Raw T P)
  | (k,.inl (.inl t)) =>
      let s := (k,t)
      {.inl s,.inl (turn s),.inr (.inl s),L.extra special s}
  | (k,.inl (.inr p)) => L.around special false p k
  | (k,.inr p) => L.around special true p k

theorem guide_hub (s : Side T) : L.guide special (hub s) =
    {.inl s,.inl (turn s),.inr (.inl s),L.extra special s} := by
  rcases s with ⟨i,t⟩
  rfl

theorem guide_slot (b : Bool) (p : P) (i : Fin 3) :
    L.guide special (slot b p i) = L.around special b p i := by
  cases b <;> rfl

theorem hub_budget (s : Side T) : (L.guide special (hub s)).card ≤ 4 := by
  rw [L.guide_hub special s]
  exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (Finset.card_le_two))))

theorem slot_budget (b : Bool) (p : P) (k : Fin 3) :
    (L.guide special (slot b p k)).card ≤ 2 := by
  rw [L.guide_slot]
  have hi := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k
  rcases hi with rfl | rfl | rfl <;> exact Finset.card_le_two

theorem covers (i : Raw T P) (h : High T P) (a : (L.roof special i).asks h) :
    i ∈ L.guide special h := by
  rcases i with s | s | ⟨i,b,p⟩
  · rcases a with rfl|rfl <;> simp [roof,sector,guide_hub]
  · by_cases eq : L.mate s = s
    · obtain ⟨w,rfl⟩ := (L.fixed _).mp eq
      rw [L.roof_wall] at a
      rcases a with rfl|rfl
      · simp [exitFan,guide_hub]
      · simp [exitFan,guide_slot,around,after_exit]
    · rw [L.roof_flip special eq] at a
      rcases a with rfl|rfl
      · simp [flip,guide_hub]
      · have he : L.extra special (L.mate s) = .inr (.inl s) := by
          rw [extra,dite_eq_right (L.mate_free eq),L.reverse]
        simp [flip,guide_hub,he]
  · have hi := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases hi with rfl|rfl|rfl
    · cases b
      · rw [L.roof_start] at a
        rcases a with rfl|rfl <;> simp [guide_hub,guide_slot,around,extra_wall,start]
      · by_cases hp : p = special
        · subst p
          simp [roof,notch,entryFan,host,Triangle.asks] at a
          rcases a with rfl|rfl <;> simp [guide_hub,guide_slot,around,extra_wall,start]
        · simp [roof,notch,entryFan,hp,Triangle.asks] at a
          rcases a with rfl|rfl <;> simp [guide_slot,around,after,hp]
    · rcases a with rfl|rfl <;> simp [roof,notch,guide_slot,around]
    · rcases a with rfl|rfl <;> simp [roof,notch,guide_slot,around]

abbrev Ticket (T P : Type) := (Raw T P × Bool × Bool) ⊕ (Bool × P)

variable (rim : Bool → P → Fin 3)

def atRim : Ticket T P → High T P
  | .inl (i,b,_) => if b then (L.roof special i).a else (L.roof special i).b
  | .inr (b,p) => slot b p (rim b p)

def code : Ticket T P → Option (Raw T P × Bool)
  | .inl (i,_,r) => some (i,r)
  | .inr _ => none

theorem code_inj {x y : Ticket T P} (e : code x = code y)
    (h : L.atRim special rim x = L.atRim special rim y) : x = y := by
  rcases x with ⟨i,b,r⟩ | ⟨b,p⟩ <;> rcases y with ⟨j,c,s⟩ | ⟨c,q⟩
  · simp [code] at e
    rcases e with ⟨rfl,rfl⟩
    have ne := (L.roof_proper special i).1
    cases b <;> cases c <;> simp [atRim,ne,Ne.symm ne] at h ⊢
  · cases e
  · cases e
  · cases b <;> cases c <;> simp [atRim,slot,first,second] at h ⊢ <;> exact h.2

def desk (h : High T P) : Finset (Option (Raw T P × Bool)) :=
  let s := ((L.guide special h) ×ˢ (Finset.univ : Finset Bool)).image some
  match h.2 with
  | .inl (.inl _) => s
  | _ => insert none s

theorem table (x : Ticket T P) :
    code x ∈ L.desk special (L.atRim special rim x) := by
  rcases x with ⟨i,b,r⟩|⟨b,p⟩
  · let h := L.atRim special rim (.inl (i,b,r))
    have asked : (L.roof special i).asks h := by
      cases b
      · exact .inr rfl
      · exact .inl rfl
    have ok : some (i,r) ∈ ((L.guide special h) ×ˢ (Finset.univ : Finset Bool)).image some :=
      Finset.mem_image.mpr ⟨(i,r), Finset.mem_product.mpr
        ⟨L.covers special i h asked,Finset.mem_univ _⟩,rfl⟩
    change some (i,r) ∈ L.desk special h
    unfold desk
    dsimp only
    split
    · exact ok
    · exact Finset.mem_insert_of_mem ok
  · cases b <;> exact Finset.mem_insert_self .. 

theorem desk_budget (h : High T P) : (L.desk special h).card ≤ 8 := by
  have n (a : High T P) :
      (((L.guide special a) ×ˢ (Finset.univ : Finset Bool)).image some).card =
        (L.guide special a).card * 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ => Option.some.inj), Finset.card_product]
    simp
  rcases h with ⟨k,(t|p)|p⟩
  · have h := L.hub_budget special (k,t)
    change (((L.guide special (hub (k,t))) ×ˢ (Finset.univ : Finset Bool)).image some).card ≤ 8
    rw [n]
    omega
  · have h := L.slot_budget special false p k
    refine (Finset.card_insert_le ..).trans ?_
    rw [n]
    change (L.guide special (slot false p k)).card * 2 + 1 ≤ 8
    omega
  · have h := L.slot_budget special true p k
    refine (Finset.card_insert_le ..).trans ?_
    rw [n]
    change (L.guide special (slot true p k)).card * 2 + 1 ≤ 8
    omega

theorem reserve :
    ∃ panel : Ticket T P → Fin 8,
      Function.Injective (fun x => (L.atRim special rim x,panel x)) := by
  let number (h : High T P) := Fintype.equivFin ↥(L.desk special h)
  let within (h : High T P) : Fintype.card ↥(L.desk special h) ≤ 8 :=
    by simpa using L.desk_budget special h
  let num (h : High T P) (x : ↥(L.desk special h)) :=
    Fin.castLE (within h) (number h x)
  let f (x : Ticket T P) := L.atRim special rim x
  refine ⟨fun x => num (f x) ⟨code x,L.table special rim x⟩,?_⟩
  intro x y eq
  have pos : f x = f y := congrArg Prod.fst eq
  have k : num (f x) ⟨code x,L.table special rim x⟩ =
      num (f y) ⟨code y,L.table special rim y⟩ := congrArg Prod.snd eq
  have key (h g : High T P) (u : code x ∈ L.desk special h) (v : code y ∈ L.desk special g)
      (same : h = g) (hit : num h ⟨code x,u⟩ = num g ⟨code y,v⟩) : code x = code y := by
    subst g
    have e : number h ⟨code x,u⟩ = number h ⟨code y,v⟩ :=
      Fin.ext (congrArg (fun z : Fin 8 => z.val) hit)
    exact congrArg Subtype.val ((number h).injective e)
  exact L.code_inj special rim (key _ _ _ _ pos k) pos

end Outline
end VertexDecision.Cap
