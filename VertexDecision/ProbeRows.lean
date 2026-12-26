import VertexDecision.GridTrace

namespace VertexDecision.Scan.ProbeRows
variable {A B C : Type}

def store (f : A → B × ℕ) : List A → List B × ℕ
  | [] => ([],1)
  | x::xs =>
    let y := f x
    let t := store f xs
    (y.1 :: t.1, y.2 + 2 + t.2)

theorem store_eq (f : A → B × ℕ) (xs : List A) :
    (store f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs <;> simp_all only [store,List.map_cons,List.map_nil]

theorem store_cost (f : A → B × ℕ) (xs : List A) (k : ℕ) (bound : ∀ x, (f x).2 ≤ k) :
    (store f xs).2 ≤ 1 + xs.length*(k+2) := by
  induction xs with
  | nil => simp [store]
  | cons x xs ih =>
    rw [store,List.length_cons,Nat.succ_mul]
    exact le_trans (Nat.add_le_add (Nat.add_le_add_right (bound x) _) ih) (by omega)

abbrev Rows (A : Type) := List (A × List Bool)

def build (f : A → (B → Bool × ℕ) × ℕ) (xs : List A) (ys : List B) :=
  store (fun x =>
    let h := f x
    let r := store h.1 ys
    ((x,r.1),h.2+r.2)) xs

theorem build_eq (f : A → (B → Bool × ℕ) × ℕ) (xs : List A) (ys : List B) :
    (build f xs ys).1 = xs.map (fun x => (x,ys.map fun y => ((f x).1 y).1)) := by
  simp only [build,store_eq]

theorem build_cost (f : A → (B → Bool × ℕ) × ℕ) (xs : List A) (ys : List B)
    (k l : ℕ) (seed : ∀ x, (f x).2 ≤ k) (cell : ∀ x y, ((f x).1 y).2 ≤ l) :
    (build f xs ys).2 ≤ 1 + xs.length*((k + (1 + ys.length*(l+2)))+2) :=
  store_cost _ _ _ fun x => Nat.add_le_add (seed x) (store_cost _ _ _ (cell x))

def check : List Bool → Bool × ℕ
  | [] => (true,1)
  | false::_ => (false,1)
  | true::t =>
    let a := check t
    (a.1,a.2+1)

theorem check_eq (l : List Bool) : (check l).1 = l.all id := by
  induction l with
  | nil => rfl
  | cons x t ih => cases x <;> simp [check,ih]

theorem check_cost (l : List Bool) : (check l).2 ≤ l.length+1 := by
  induction l with
  | nil => rfl
  | cons x t ih => cases x <;> simp only [check,List.length_cons] <;> omega

def lookup (z : A) : Rows A → A × ℕ
  | [] => (z,1)
  | (x,r)::t =>
    let u := check r
    if u.1 then (x,u.2+2) else
      let a := lookup z t
      (a.1,u.2+2+a.2)

theorem lookup_eq (z : A) (g : A → List Bool) (xs : List A) :
    (lookup z (xs.map fun x => (x,g x))).1 =
      (xs.find? fun x => (g x).all id).getD z := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    cases e : (g x).all id <;> simp only [List.map_cons,lookup,check_eq,e,List.find?,ih] <;> simp

theorem lookup_cost (z : A) (g : A → List Bool) (xs : List A) (n : ℕ)
    (h : ∀ x, (g x).length ≤ n) :
    (lookup z (xs.map fun x => (x,g x))).2 ≤ 1 + xs.length*(n+3) := by
  induction xs with
  | nil => simp [lookup]
  | cons x t ih =>
    have c := (check_cost (g x)).trans (Nat.add_le_add_right (h x) 1)
    rw [List.map_cons,lookup,List.length_cons,Nat.succ_mul]
    dsimp only
    split <;> dsimp only <;> omega

def search (z : A) (f : A → (B → Bool × ℕ) × ℕ) (xs : List A) (ys : List B) :=
  let book := build f xs ys
  let pick := lookup z book.1
  (pick.1,book.2+pick.2)

theorem search_eq (z : A) (f : A → (B → Bool × ℕ) × ℕ) (xs : List A) (ys : List B) :
    (search z f xs ys).1 = (xs.find? fun x => ys.all fun y => ((f x).1 y).1).getD z := by
  simp only [search,build_eq,lookup_eq,List.all_map,Function.comp_def,id_eq]

theorem search_cost (z : A) (f : A → (B → Bool × ℕ) × ℕ) (xs : List A) (ys : List B)
    (k l : ℕ) (seed : ∀ x, (f x).2 ≤ k) (cell : ∀ x y, ((f x).1 y).2 ≤ l) :
    (search z f xs ys).2 ≤ 2 + xs.length*(k+6+ys.length*(l+3)) := by
  have c := build_cost f xs ys k l seed cell
  have h := lookup_cost z (fun x => ys.map fun y => ((f x).1 y).1) xs ys.length (by simp)
  simp only [search,build_eq]
  exact le_trans (Nat.add_le_add c h) (by ring_nf; exact le_rfl)

section
variable [DecidableEq A]

def fetch (x : A) : List (A × C) → Option C × ℕ
  | [] => (none,1)
  | (a,c)::t =>
    if x = a then (some c,1) else
      let v := fetch x t
      (v.1,1+v.2)

theorem fetch_cost (x : A) (l : List (A × C)) : (fetch x l).2 ≤ l.length+1 := by
  induction l with
  | nil => rfl
  | cons y l ih => rcases y with ⟨a,c⟩;rw [fetch,List.length_cons];split <;> dsimp only <;> omega

def read (l : List (A × C)) (f : A → C) (x : A) : C :=
  match (fetch x l).1 with
  | some c => c
  | none => f x

theorem read_cons (l : List (A × C)) (f : A → C) (x : A) (c : C) :
    read ((x,c)::l) f = Function.update (read l f) x c := by
  funext y
  by_cases h : y=x
  · subst y
    simp [read,fetch]
  simp only [Function.update_of_ne h,read,fetch,ite_eq_right h]

theorem fetch_hit (l : List (A × C)) (x : A) (h : x ∈ l.map Prod.fst) :
    ∃ c, (fetch x l).1 = some c := by
  induction l with
  | nil => simp at h
  | cons y t ih =>
    rcases y with ⟨a,c⟩
    by_cases e : x = a
    · exact ⟨c,by simp [fetch,e]⟩
    simp only [List.map_cons,List.mem_cons,e,false_or] at h
    simpa only [fetch,ite_eq_right e] using ih h

end
end VertexDecision.Scan.ProbeRows
