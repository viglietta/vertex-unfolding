import ValidGraph
import ValidForms
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR Flare Flare.Sections Relation

namespace VertexMachine.Check
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}
   {a : A → Table} {i j k : ∀ x, (a x).Vertices} {f g : ∀ x, (a x).Faces}

def readTable (w : A → Word) (a : A → Table) := Fast w fun x => Binary.table (a x)

abbrev edge (t : Table) := Rim.byRows t.includes
abbrev position (t : Table) := spatial ∘ t.coordinates.get
abbrev face (t : Table) := FaceOn (position t) t.includes
abbrev Sphere (t : Table) := PolyhedralSphere (face t) (position t) t.includes (edge t)

namespace readTable

theorem via (h : readTable w a) (p : B → A) (e : Fast u (fun x => w (p x))) :
    readTable u (fun x => a (p x)) := Fast.via h p e

theorem coords (h : readTable w a) : Starts w (fun x => Binary.pack Binary.point (a x).coordinates) :=
  ⟨fun x => Binary.pack (Binary.pack Binary.number) (a x).rows,h⟩

theorem rows (h : readTable w a) :
    Fast w fun x => Binary.pack (Binary.pack Binary.number) (a x).rows :=
  (Fast.call h skipP.list.short.time).change fun _ => skipP.list.spec _ _

theorem vlen (h : readTable w a) : Len w fun x => (a x).coordinates.length :=
  listLen h.coords

theorem flen (h : readTable w a) : Len w fun x => (a x).rows.length := listLen (whole h.rows)

def verts (h : readTable w a) : Enum w fun x => (a x).Vertices := Enum.fin h.vlen

def faces (h : readTable w a) : Enum w fun x => (a x).Faces := Enum.fin h.flen

theorem point (h : readTable w a) (p : Ix w i) :
    XYZ w fun x => (a x).coordinates.get (i x) := readXYZ (fetch skipP h.coords i p)

theorem uses (h : readTable w a) (q : Ix w f) (p : Ix w i) :
    Test w fun x => (a x).includes (f x) (i x) := by
  let l (x : A) := (a x).rows.get (f x)
  have r : Starts w (fun x => Binary.pack Binary.number (l x)) :=
    fetch skipN.list (whole h.rows) f q
  refine (Enum.some (Enum.fin (listLen r)) (d:=fun x k => (l x).get k = (i x).val)
    ?_).iff fun x => List.mem_iff_get.symm
  intro B v j k m z
  obtain ⟨t,b⟩ := r
  obtain ⟨s,c⟩ := fetch skipN (l:=fun x => l (j x)) ⟨fun x => t (j x),b.via j m⟩ k z
  refine (Test.num (c.capped (h.vlen.via j m)) (p.via j m)).iff fun x => ?_
  dsimp only
  rw [show Bloom.Search.Binary.number (Binary.number ((l (j x)).get (k x)) ++ s x) =
    ((l (j x)).get (k x),s x) from read_eq _ _]
  have := (i (j x)).isLt
  dsimp only
  omega

theorem side (h : readTable w a) (p : Ix w i) (q : Ix w j) :
    Test w fun x => edge (a x) (i x) (j x) := by
  apply Test.and (Test.distinct p q)
  apply h.faces.some
  intro B v m b r t
  have hb : Ix v b := t
  have s := h.via m r
  apply s.faces.some
  intro C z d c y u
  have hc : Ix z c := u
  have hg := hb.via d y
  have v0 := (p.via m r).via d y
  have v1 := (q.via m r).via d y
  have l := s.via d y
  exact (Test.distinct hg hc).and ((l.uses hg v0).and ((l.uses hg v1).and
    ((l.uses hc v0).and (l.uses hc v1))))

theorem incident (h : readTable w a) (p : Ix w i) :
    Len w fun x => Flags.mass (fun f => (a x).includes f (i x)) :=
  h.faces.mass (fun _ => Source.key_inj) fun m b r t => (h.via m r).uses (f:=b) t (p.via m r)

theorem sides (h : readTable w a) (p : Ix w f) :
    Len w fun x => Flags.mass ((a x).includes (f x)) :=
  h.verts.mass (fun _ => Source.key_inj) fun m b r t => (h.via m r).uses (i:=b) (p.via m r) t

def Restricted (t : Table) : Prop :=
  (∀ i, Flags.mass (t.includes i) ≤ 12) ∧ ∀ v, Flags.mass (fun i => t.includes i v) ≤ 25

theorem restricted (h : readTable w a) : Test w fun x => Restricted (a x) := by
  apply Test.and
  · apply h.faces.all
    intro B u m b r t
    exact Test.le ((h.via m r).sides (f:=b) t) (Len.const 12)
  apply h.verts.all
  intro B u m b r t
  exact Test.le ((h.via m r).incident (i:=b) t) (Len.const 25)

theorem euler (h : readTable w a) : Test w fun x =>
    2 * (Fintype.card (a x).Vertices + Fintype.card (a x).Faces) =
      Fintype.card {p : (a x).Vertices × (a x).Vertices // edge (a x) p.1 p.2} + 4 := by
  have e := (h.verts.pair h.verts).mass (d:=fun x p => edge (a x) p.1 p.2)
    (fun _ => Source.prod_inj Source.key_inj Source.key_inj)
    (fun m b r t => (h.via m r).side (i:=fun x => (b x).1) (j:=fun x => (b x).2) (left t) (right t))
  refine (Test.num ((Len.const 2).mul (h.vlen.add h.flen)) (e.add (Len.const 4))).iff ?_
  intro x
  simp only [Table.Vertices,Table.Faces,Fintype.card_fin,Flags.mass]

end readTable

end
end VertexMachine.Check
