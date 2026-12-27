import Count

namespace GirthFourteen

def Paired (g : Graph) (s : List Nat) : Prop :=
  ∀ x ∈ s, ∃ y ∈ s, y ∈ g x ∧ ∀ z ∈ s, z ∈ g x → z = y

theorem mapUnique {l : List Nat} {f : Nat → Nat} (h : (l.map f).Nodup)
    {i j : Nat} (hi : i ∈ l) (hj : j ∈ l) (eq : f i = f j) : i = j := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hi with rfl | u <;> rcases List.mem_cons.mp hj with rfl | v
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,v,eq.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,u,eq⟩))
    · exact ih nd u v

namespace Packing

variable {g : Graph} {n : Nat} {s : List Nat} {c : Nat → Nat} {p : List Nat}
  (F : Packing g n s c p [])

def Exhausts := (List.range n).Perm (s ++ F.ends (p++[]) (p++[]))

theorem offSet (h : F.Exhausts) {x y : Nat} (e : F.Link x y) : x ∉ s := by
  have nd := h.nodup (List.nodup_range n)
  have dis := (List.pairwise_append.mp nd).2.2
  have j : F.Joins (F.root x) (F.root y) x y := ⟨e,rfl,rfl⟩
  have mem : x ∈ F.ends (p++[]) (p++[]) :=
    List.mem_flatMap.mpr ⟨_,F.valid x e.1,List.mem_map.mpr ⟨_,
      List.mem_filter.mpr ⟨F.valid y (F.linkSym e).1,F.edge_iff.mpr ⟨x,y,j⟩⟩,F.tip_eq j⟩⟩
  exact fun hx => dis x hx x mem rfl

theorem mateRoot (h : F.Exhausts) {x y : Nat} (hx : x ∈ s) (hy : y ∈ s)
    (e : y ∈ g x) : c x = c y := by
  have bound := List.mem_range.mp (F.dom.2.1 hx)
  have ne := ((F.simple x bound).2 y e).2.1
  by_cases tree : F.Tree x y
  · rcases tree.2.2 with a | b | t
    · exact False.elim (ne ((F.fixed x hx).symm.trans a))
    · exact False.elim (ne (b.symm.trans (F.fixed y hy)))
    · exact t.2.2
  exact False.elim (F.offSet h ⟨bound,e,tree⟩ hx)

theorem matching (h : F.Exhausts) : Paired g s := by
  intro x hx
  have bound := List.mem_range.mp (F.dom.2.1 hx)
  obtain ⟨y,e,hy⟩ := F.dom.2.2 x bound
  refine ⟨y,hy,e,?_⟩
  intro z hz f
  have a := (F.mateRoot h hx hy e).symm
  have b := (F.mateRoot h hx hz f).symm
  have root : c x ∈ p := by simpa [root,F.fixed x hx] using F.valid x bound
  exact shortList (by simp [fiber,hz,b]) (by simp [fiber,hy,a]) (by simp [fiber,hx])
    (F.sets.pair _ root) ((F.simple _ bound).2 _ f).2.1.symm
    ((F.simple _ bound).2 _ e).2.1.symm

theorem exclusive (h : F.Exhausts) {x y z : Nat} (a : F.Link x y) (d : F.Link x z) :
    y = z := by
  have nd := (List.pairwise_append.mp (h.nodup (List.nodup_range n))).2.1
  have row := (List.pairwise_flatMap.mp nd).1 _ (F.valid _ a.1)
  have e : F.Joins (F.root x) (F.root y) x y := ⟨a,rfl,rfl⟩
  have f : F.Joins (F.root x) (F.root z) x z := ⟨d,rfl,rfl⟩
  have eq := mapUnique row
    (List.mem_filter.mpr ⟨F.valid _ (F.linkSym a).1,F.edge_iff.mpr ⟨_,_,e⟩⟩)
    (List.mem_filter.mpr ⟨F.valid _ (F.linkSym d).1,F.edge_iff.mpr ⟨_,_,f⟩⟩)
    ((F.tip_eq e).trans (F.tip_eq f).symm)
  exact (F.unique a d rfl eq).2

theorem interior (h : F.Exhausts) {x y : Nat} (a : F.Link x y) :
    (g x).Perm [F.anchor x,y] := by
  have no := F.offSet h a
  have bound : 2 ≤ (g x).length := F.degree _ a.1
  refine exhaust (F.simple _ a.1).1 ?_ bound
  intro z hz
  have le := ((F.simple _ a.1).2 _ hz).1
  by_cases eq : z = F.anchor x
  · simp [eq]
  have link : F.Link x z := by
    refine ⟨a.1,hz,?_⟩
    rintro ⟨_,_,e | e | t⟩
    · exact eq e.symm
    · exact no (e ▸ F.selected z le)
    · exact no t.1
  simp [F.exclusive h link a]

theorem outsideDegree (h : F.Exhausts) {x : Nat} (hx : x < n) (no : x ∉ s) :
    (g x).length = 2 := by
  obtain ⟨_,e⟩ := F.outside hx no
  exact (F.interior h e).length_eq

end Packing
end GirthFourteen
