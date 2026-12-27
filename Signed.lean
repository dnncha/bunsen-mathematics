import Compression
import Isomorphism

namespace GirthFourteen

theorem arcRight {a b : List Nat} (perm : a.Perm b) (t : Relation) (x : List Nat) :
    arcs t x a = arcs t x b := by
  induction x with
  | nil => rfl
  | cons i l ih => rw [arcs,arcs,(perm.filter (t i)).length_eq,ih]

theorem arcMap (t : Relation) (sym : ∀ i j, t i j = t j i)
    {p q : List Nat} {f : Nat → Nat} (perm : (p.map f).Perm q) :
    arcs t q q = arcs (fun i j => t (f i) (f j)) p p := by
  rw [← arcRight perm t q,arcs_swap sym,← arcRight perm t (p.map f)]
  have aux (l : List Nat) : arcs t (l.map f) (p.map f) = arcs (fun i j => t (f i) (f j)) l p := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,arcs,arcs,List.filter_map,List.length_map,ih]; rfl
  exact aux _

theorem compareRows {a b : Nat → Bool} (l : List Nat)
    (imp : ∀ i ∈ l, a i = true → b i = true) :
    (l.filter a).length ≤ (l.filter b).length ∧
    ((l.filter a).length = (l.filter b).length → ∀ i ∈ l, b i = true → a i = true) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨le,back⟩ := ih (fun _ hx => imp _ (List.mem_cons_of_mem _ hx))
    have top := imp i (by simp)
    rw [List.filter_cons,List.filter_cons]
    cases x : a i <;> cases y : b i <;> simp [x,y] at top ⊢
    all_goals first | exact ⟨le,back⟩ | omega | exact False.elim top

theorem compareArcs {r t : Relation} (x y : List Nat)
    (imp : ∀ i ∈ x, ∀ j ∈ y, r i j = true → t i j = true) :
    arcs r x y ≤ arcs t x y ∧
    (arcs r x y = arcs t x y → ∀ i ∈ x, ∀ j ∈ y, t i j = true → r i j = true) := by
  induction x with
  | nil => simp [arcs]
  | cons i l ih =>
    obtain ⟨le,back⟩ := ih (fun _ hx => imp _ (List.mem_cons_of_mem _ hx))
    obtain ⟨first,z⟩ := compareRows _ (imp i (by simp))
    rw [arcs,arcs]
    refine ⟨by omega,?_⟩
    intro eq j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact z (by omega)
    · exact back (by omega) _ mem

namespace Matched

def Iso (D E : Matched) :=
  ∃ (f : Nat → Nat) (v : Nat → Bool), (D.pairs.map f).Perm E.pairs ∧
    ∀ i ∈ D.pairs, ∀ j ∈ D.pairs, ∀ x y, (x,y) ∈ D.links i j ↔
      (x != v i,y != v j) ∈ E.links (f i) (f j)

variable {D E : Matched}

theorem signedIso (a : D.Qualifies) (b : E.Qualifies) (sz : D.twiceSize = E.twiceSize)
    {f : Nat → Nat} {v : Nat → Bool} (s : Relabel D.edge D.mark E.edge E.mark D.pairs E.pairs f v) :
    D.Iso E := by
  have len := s.perm.length_eq
  rw [List.length_map] at len
  rw [a.sizeEq,b.sizeEq,arcMap _ b.toSimplePairs.symm s.perm,len] at sz
  have back := (compareArcs (r := D.edge) (t := fun i j => E.edge (f i) (f j)) D.pairs D.pairs
    (fun i hi j hj e => (s.link i hi j hj e).1)).2 (Nat.add_left_cancel sz)
  refine ⟨f,v,s.perm,?_⟩
  intro i hi j hj x y
  have fi := s.perm.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have fj := s.perm.subset (List.mem_map.mpr ⟨j,hj,rfl⟩)
  have link (e : D.edge i j = true) : (D.mark i j != v i,D.mark j i != v j) ∈ E.links (f i) (f j) := by
    obtain ⟨ok,one⟩ := s.link i hi j hj e
    have two := (s.link j hj i hi ((a.toSimplePairs.symm _ _).trans e)).2
    rw [← one,← two]
    exact b.stored fi fj ok
  constructor
  · intro l
    rw [← a.marks hi hj l,← a.marks hj hi (a.sym _ _ _ _ l)]
    exact link (memEdge.mpr ⟨_,_,l⟩)
  · intro l
    have e := back i hi j hj (memEdge.mpr ⟨_,_,l⟩)
    have same := b.singleton fi fj l (link e)
    have cancel : ∀ x y z : Bool, (x != z) = (y != z) → x = y := by decide
    rw [cancel _ _ _ same.1,cancel _ _ _ same.2]
    exact a.stored hi hj e

theorem isoLabel (a : D.Qualifies) (b : E.Qualifies) (s : D.Iso E) :
    ∃ f v, Relabel D.edge D.mark E.edge E.mark D.pairs E.pairs f v := by
  obtain ⟨f,v,p,h⟩ := s
  refine ⟨f,v,p,?_⟩
  intro i hi j hj e
  have l := (h i hi j hj _ _).mp (a.stored hi hj e)
  exact ⟨memEdge.mpr ⟨_,_,l⟩,b.marks (p.subset (List.mem_map.mpr ⟨i,hi,rfl⟩))
    (p.subset (List.mem_map.mpr ⟨j,hj,rfl⟩)) l⟩

end Matched
end GirthFourteen
