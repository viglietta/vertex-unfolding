import VertexMachine.Reach
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
variable {A B : Type} {w : A → Word} {u : B → Word} {f v : A → ℕ}
  {a : (x : A) → Indexed (f x) (v x)}
  {i j : (x : A) → Fin (v x)} {g h : (x : A) → Fin (f x)}

abbrev Node (m n : ℕ) := Fin m ⊕ Fin n

def tag (m n : ℕ) : Node m n → Word
  | .inl y => false :: key y
  | .inr y => true :: key y

theorem tag_inj (m n : ℕ) : Function.Injective (tag m n) := by
  rintro (a | a) (b | b) e <;> simp [tag,key,rep,List.replicate_inj,Fin.ext_iff] at * <;> assumption

abbrev Tags (w : A → Word) {f v : A → ℕ} (x : (i : A) → Node (f i) (v i)) :=
  Fast w fun i => tag (f i) (v i) (x i)

theorem faceTag (v : A → ℕ) (p : Ix w g) : Tags w (v:=v) fun x => .inl (g x) :=
  (Fast.const [false]).cat p

theorem vertTag (f : A → ℕ) (p : Ix w i) : Tags w (f:=f) fun x => .inr (i x) :=
  (Fast.const [true]).cat p

theorem nodesT (s : Access w a) :
    Rows w (fun x => (List.finRange (f x)).map Sum.inl ++ (List.finRange (v x)).map Sum.inr)
      (fun x => tag (f x) (v x)) := by
  have t := Rows.transform (enum s.faces) (d:=fun _ i => false :: key i)
    (fun _ _ _ p => (Fast.const [false]).cat p)
  have z := Rows.transform (enum s.verts) (d:=fun _ i => true :: key i)
    (fun _ _ _ p => (Fast.const [true]).cat p)
  have cat (x y : List Word) : encodeList x ++ encodeList y = encodeList (x ++ y) := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      simp only [encodeList,List.cons_append,pairWords,List.append_assoc,ih]
  refine (t.cat z).change fun x => ?_
  dsimp only
  rw [cat,List.map_append,List.map_map,List.map_map]
  rfl

variable {b c : (x : A) → Node (f x) (v x)}

theorem nodeCase (p : Tags w b) {d : (x : A) → Node (f x) (v x) → Word}
    (l : ∀ {B : Type} {u : B → Word} (j : B → A) (z : (x : B) → Fin (f (j x))),
      Fast u (fun x => w (j x)) → Ix u z → Fast u (fun x => d (j x) (.inl (z x))))
    (r : ∀ {B : Type} {u : B → Word} (j : B → A) (z : (x : B) → Fin (v (j x))),
      Fast u (fun x => w (j x)) → Ix u z → Fast u (fun x => d (j x) (.inr (z x)))) :
    Fast w fun x => d x (b x) := by
  obtain ⟨a,atime,ae⟩ := l (u:=more w f) Sigma.fst Sigma.snd (outer _ _) (idx _ _)
  obtain ⟨z,ztime,ze⟩ := r (u:=more w v) Sigma.fst Sigma.snd (outer _ _) (idx _ _)
  have input := (Fast.self w).pair p.tail
  refine (p.sign.branch (input.call ztime) (input.call atime)).change fun x => ?_
  cases b x with
  | inl y => exact ae ⟨x,y⟩
  | inr y => exact ze ⟨x,y⟩

theorem diffIx (p : Ix w i) (q : Ix w j) : Bit w fun x => decide (i x ≠ j x) := by
  refine (bneg (matchIx p q)).change fun x => ?_
  simp

theorem memberT {l : (x : A) → List (Fin (v x))} (s : Indices w l) (p : Ix w i) :
    Bit w (fun x => (l x).contains (i x)) :=
  (inside s p).change fun x => by congr 1

theorem adjacentT (s : Access w a) (p : Ix w i) (q : Ix w j) :
    Bit w fun x => Hinge.adjacent (List.finRange (f x)) (a x).row (i x) (j x) := by
  unfold Hinge.adjacent
  apply band (diffIx p q)
  apply Rows.any (enum s.faces)
  intro B v t l e y
  have d : Ix v l := y
  have r := s.via t e
  apply Rows.any (enum r.faces)
  intro C u z m k o
  have h : Ix u m := o
  have j := extend d z k
  have a1 := (r.via z k).atRow j
  have a2 := (r.via z k).atRow h
  have x1 := extend (extend p t e) z k
  have x2 := extend (extend q t e) z k
  exact band (band (band (band (diffIx j h) (memberT a1 x1)) (memberT a1 x2))
    (memberT a2 x1)) (memberT a2 x2)

theorem spokeT (s : Access w a) (p : Ix w i) (t : Ix w g) (q : Ix w j) :
    Bit w fun x => Hinge.spoke (List.finRange (f x)) (a x).row (i x) (g x) (j x) :=
  band (band (memberT (s.atRow t) p) (adjacentT s p q)) (memberT (s.atRow t) q)

end
end VertexMachine
