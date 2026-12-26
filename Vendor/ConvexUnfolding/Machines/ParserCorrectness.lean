module

public import ConvexUnfolding.Machines.ParserRuntime

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Exact parser refinement for the concrete unary-to-CNS program. Clause order,
literal order, signs, and the complete occurring-variable bound are retained.
-/

@[expose] public section
namespace ConvexUnfolding.MachineCounting.Serializer

open Complexity
open Complexity.StackMachine (set)
open ConvexUnfolding.BinarySource (encodeNat)

structure View where
  source : Word
  variables : Nat
  emitted : Word

def view (r : Store) : View := ⟨r input,(r maximum).length,r output⟩

def iterateView {S : Type} (process : S → Option S) : Nat → S → Option S
  | 0,s => some s
  | n+1,s => (process s).bind (iterateView process n)

theorem map_iterations {S : Type} (j : Reg) (process : Store → Option Store)
    (project : Store → S) (stepView : S → Option S)
    (hset : ∀ r xs, project (set r j xs)=project r)
    (hstep : ∀ r, Option.map project (process r)=stepView (project r))
    (n : Nat) (r : Store) :
    Option.map project (iterations j process n r)=iterateView stepView n (project r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    let r₁ := set r j (List.replicate n true)
    have hv := hstep r₁
    rw [hset] at hv
    cases hp : process r₁ with
    | none =>
      have hx : stepView (project r)=none := by simpa [hp] using hv.symm
      simp only [iterations,iterateView]
      change Option.map project ((process r₁).bind _)=(stepView (project r)).bind _
      rw [hp,hx]
      rfl
    | some mid =>
      have hx : stepView (project r)=some (project mid) := by simpa [hp] using hv.symm
      simp only [iterations,iterateView]
      change Option.map project ((process r₁).bind _)=(stepView (project r)).bind _
      rw [hp,hx]
      exact ih mid

theorem view_counter (j : Reg) (hj : j=outer ∨ j=inner) (r : Store) (xs : Word) :
    view (set r j xs)=view r := by
  rcases hj with rfl|rfl <;> simp [view]

def listBound {A : Type} (bound : A → Nat) : List A → Nat
  | [] => 0
  | a::as => max (bound a) (listBound bound as)

def itemView {A : Type} (parse : SAT.Parser A) (enc : A → Word) (bound : A → Nat)
    (s : View) : Option View := do
  let (a,rest) ← parse s.source
  pure ⟨rest,max (bound a) s.variables,(enc a).reverse++s.emitted⟩

theorem iterate_itemView {A : Type} (parse : SAT.Parser A) (enc : A → Word)
    (bound : A → Nat) (n : Nat) (s : View) :
    iterateView (itemView parse enc bound) n s = (do
      let (as,rest) ← SAT.readMany parse n s.source
      pure ⟨rest,max (listBound bound as) s.variables,(as.flatMap enc).reverse++s.emitted⟩) := by
  induction n generalizing s with
  | zero => simp [iterateView,SAT.readMany,listBound]
  | succ n ih =>
    cases hp : parse s.source with
    | none => simp [iterateView,itemView,SAT.readMany,hp]
    | some pair =>
      obtain ⟨a,tail⟩ := pair
      simp only [iterateView,itemView,hp,Option.bind_some]
      change iterateView (itemView parse enc bound) n
        ⟨tail,max (bound a) s.variables,(enc a).reverse++s.emitted⟩ = _
      rw [ih]
      cases ht : SAT.readMany parse n tail with
      | none => simp [SAT.readMany,hp,ht]
      | some pair =>
        obtain ⟨as,rest⟩ := pair
        have hm : max (listBound bound as) (max (bound a) s.variables) =
            max (max (bound a) (listBound bound as)) s.variables := by omega
        simp [SAT.readMany,hp,ht,listBound,List.flatMap_cons,List.reverse_append,List.append_assoc,hm]

theorem listBound_literals (c : SAT.Clause) :
    listBound (fun l : SAT.Literal=>l.var+1) c=SAT.clauseBound c := by
  induction c with
  | nil => rfl
  | cons l c ih => simp [listBound,SAT.clauseBound,ih]

theorem listBound_clauses (f : SAT.CNF) : listBound SAT.clauseBound f=SAT.variableBound f := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [listBound,SAT.variableBound,ih]

theorem literalStep_view (r : Store) :
    Option.map view (literalStep r)=itemView SAT.readLiteral BinarySource.encodeLiteral
      (fun l=>l.var+1) (view r) := by
  cases hp : SAT.readLiteral (r input) with
  | none => simp [literalStep,itemView,view,hp]
  | some pair =>
    obtain ⟨l,rest⟩ := pair
    simp [literalStep,itemView,view,literalResult,hp]

theorem literalsStep_view (n : Nat) (r : Store) : Option.map view (literalsStep n r) = (do
    let (c,rest) ← SAT.readMany SAT.readLiteral n (r input)
    pure ⟨rest,max (SAT.clauseBound c) (r maximum).length,
      (c.flatMap BinarySource.encodeLiteral).reverse++r output⟩) := by
  have hh := map_iterations inner literalStep view
    (itemView SAT.readLiteral BinarySource.encodeLiteral (fun l=>l.var+1))
    (view_counter inner (Or.inr rfl)) literalStep_view n r
  rw [iterate_itemView] at hh
  simpa [literalsStep,view,listBound_literals] using hh

theorem clauseStep_view (r : Store) : Option.map view (clauseStep r) =
    itemView SAT.readClause BinarySource.encodeClause SAT.clauseBound (view r) := by
  cases hp : SAT.readNat (r input) with
  | none => simp [clauseStep,itemView,view,SAT.readClause,SAT.readList,hp]
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    simp only [clauseStep,hp,Option.bind_some]
    change Option.map view (literalsStep n (countResult inner r n rest))=_
    rw [literalsStep_view]
    simp only [countResult,StackMachine.set_other _ (by decide : input≠output),
      StackMachine.set_other _ (by decide : input≠inner),StackMachine.set_other _ (by decide : input≠number),
      StackMachine.set_same]
    cases ht : SAT.readMany SAT.readLiteral n rest with
    | none => simp [itemView,view,SAT.readClause,SAT.readList,hp,ht]
    | some pair =>
      obtain ⟨c,tail⟩ := pair
      have hlen := (SAT.readMany_eq_some SAT.readLiteral SAT.encodeLiteral SAT.readLiteral_eq_some ht).1
      simp [itemView,view,SAT.readClause,SAT.readList,hp,ht,BinarySource.encodeClause,
        hlen,List.reverse_append,List.append_assoc]

theorem clausesStep_view (n : Nat) (r : Store) : Option.map view (clausesStep n r) = (do
    let (f,rest) ← SAT.readMany SAT.readClause n (r input)
    pure ⟨rest,max (SAT.variableBound f) (r maximum).length,
      (f.flatMap BinarySource.encodeClause).reverse++r output⟩) := by
  have hh := map_iterations outer clauseStep view
    (itemView SAT.readClause BinarySource.encodeClause SAT.clauseBound)
    (view_counter outer (Or.inl rfl)) clauseStep_view n r
  rw [iterate_itemView] at hh
  simpa [clausesStep,view,listBound_clauses] using hh

def encodedBody (f : SAT.CNF) : Word := encodeNat f.length++f.flatMap BinarySource.encodeClause

def cnfStep (r : Store) : Option Store := do
  let (n,rest) ← SAT.readNat (r input)
  clausesStep n (countResult outer r n rest)

theorem cnfStep_view (r : Store) : Option.map view (cnfStep r) = (do
    let (f,rest) ← SAT.readCNF (r input)
    pure ⟨rest,max (SAT.variableBound f) (r maximum).length,(encodedBody f).reverse++r output⟩) := by
  cases hp : SAT.readNat (r input) with
  | none => simp [cnfStep,SAT.readCNF,SAT.readList,hp]
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    simp only [cnfStep,hp,Option.bind_some]
    change Option.map view (clausesStep n (countResult outer r n rest))=_
    rw [clausesStep_view]
    simp only [countResult,StackMachine.set_other _ (by decide : input≠output),
      StackMachine.set_other _ (by decide : input≠outer),StackMachine.set_other _ (by decide : input≠number),
      StackMachine.set_same]
    cases ht : SAT.readMany SAT.readClause n rest with
    | none => simp [SAT.readCNF,SAT.readList,hp,ht]
    | some pair =>
      obtain ⟨f,tail⟩ := pair
      have hlen := (SAT.readMany_eq_some SAT.readClause SAT.encodeClause SAT.readClause_eq_some ht).1
      simp [SAT.readCNF,SAT.readList,hp,ht,encodedBody,hlen,List.reverse_append,List.append_assoc]

theorem map_testEmpty (expected : Option Store) :
    Option.map view (expected.bind (fun r=>if (r input).isEmpty then some r else none)) =
      (expected.map view).bind (fun v=>if v.source.isEmpty then some v else none) := by
  cases expected with
  | none => rfl
  | some r =>
    cases h : (r input).isEmpty <;>
      simp only [Option.bind_some,Option.map_some,view,h,Bool.false_eq_true,ite_false,ite_true,Option.map_none]

theorem parseStep_view (r : Store) : Option.map view (parseStep r) =
    match SAT.decode (r input) with
    | none => none
    | some f => some ⟨[],max (SAT.variableBound f) (r maximum).length,(encodedBody f).reverse++r output⟩ := by
  have hp : parseStep r=(cnfStep r).bind (fun out=>if (out input).isEmpty then some out else none) := by
    cases h : SAT.readNat (r input) <;> simp [parseStep,cnfStep,h]
  rw [hp,map_testEmpty,cnfStep_view]
  cases hc : SAT.readCNF (r input) with
  | none => simp [SAT.decode,hc]
  | some pair =>
    obtain ⟨f,rest⟩ := pair
    cases rest with
    | nil => simp [SAT.decode,hc]
    | cons b rest => simp [SAT.decode,hc]

theorem flatMap_length_le_twice {A : Type} (enc old : A → Word)
    (hlen : ∀ a, (enc a).length≤2*(old a).length) (as : List A) :
    (as.flatMap enc).length≤2*(SAT.writeValues old as).length := by
  induction as with
  | nil => simp [SAT.writeValues]
  | cons a as ih =>
    have ha:=hlen a
    simp only [List.flatMap_cons,List.length_append,SAT.writeValues]
    omega

theorem binary_literal_length (l : SAT.Literal) :
    (BinarySource.encodeLiteral l).length≤2*(SAT.encodeLiteral l).length := by
  have hn:=encodeNat_length_le l.var
  simp only [BinarySource.encodeLiteral,List.length_cons,SATBounds.encodeLiteral_length]
  omega

theorem binary_clause_length (c : SAT.Clause) :
    (BinarySource.encodeClause c).length≤2*(SAT.encodeClause c).length := by
  have hn:=encodeNat_length_le c.length
  have hc:=flatMap_length_le_twice BinarySource.encodeLiteral SAT.encodeLiteral binary_literal_length c
  simp only [BinarySource.encodeClause,List.length_append,SAT.encodeClause,SAT.writeList,
    SATBounds.writeNat_length]
  omega

theorem encodedBody_length (f : SAT.CNF) : (encodedBody f).length≤2*(SAT.encode f).length := by
  have hn:=encodeNat_length_le f.length
  have hf:=flatMap_length_le_twice BinarySource.encodeClause SAT.encodeClause binary_clause_length f
  simp only [encodedBody,List.length_append,SAT.encode,SAT.writeList,SATBounds.writeNat_length]
  omega

end ConvexUnfolding.MachineCounting.Serializer
