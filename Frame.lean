import Rich
import Shapes

namespace GirthFourteen

structure Frame (r : Relation) (rs cs : List Nat) : Prop where
  rows : rs.Nodup
  cols : cs.Nodup
  width : 5 ≤ cs.length
  order : rs.length ≤ cs.length
  cap : cs.length ≤ 6
  full : ∃ t : List Nat, t ⊆ rs ∧ t.Nodup ∧ 4 ≤ t.length ∧ ∀ x ∈ t, ∀ y ∈ cs, r x y = true
  degree : ∀ x ∈ rs, 4 ≤ (cs.filter (r x)).length

theorem filterMin {l : List Nat} (nd : l.Nodup) {f : Nat → Bool} (k : Nat)
    (bound : ∀ s : List Nat, s ⊆ l → s.Nodup → (∀ x ∈ s, f x = false) → s.length ≤ k) :
    l.length ≤ (l.filter f).length + k := by
  have cap := bound (l.filter fun x => !f x) (List.filter_sublist _).subset
    (nd.sublist (List.filter_sublist _)) (fun _ hx => by simpa using (List.mem_filter.mp hx).2)
  have := size_split f l
  omega

theorem oneMissing {cs : List Nat} (dy : cs.Nodup) (len : 5 ≤ cs.length)
    {f : Nat → Bool} {a : Nat} (only : ∀ y ∈ cs, f y = false → y = a) :
    4 ≤ (cs.filter f).length := by
  have := filterMin dy (f := f) 1 fun _ sub nd all =>
    atMostOne nd fun i hi j hj => (only i (sub hi) (all _ hi)).trans (only j (sub hj) (all _ hj)).symm
  omega

theorem twoMissing {cs : List Nat} (dy : cs.Nodup) (len : 6 ≤ cs.length)
    {f : Nat → Bool} {a b : Nat} (only : ∀ y ∈ cs, f y = false → y = a ∨ y = b) :
    4 ≤ (cs.filter f).length := by
  have cap := filterMin dy (f := f) 2 (by
    intro l sub nd all
    by_cases mem : a ∈ l
    · have h (z : Nat) (hz : z ∈ l.erase a) : z = b :=
        (only z (sub (List.erase_subset _ _ hz)) (all _ (List.erase_subset _ _ hz))).resolve_left
          fun eq => nd.not_mem_erase (eq ▸ hz)
      have := atMostOne (nd.erase a) fun i hi j hj => (h i hi).trans (h j hj).symm
      rw [List.length_erase_of_mem mem] at this
      omega
    · have h (z : Nat) (hz : z ∈ l) : z = b :=
        (only z (sub hz) (all _ hz)).resolve_left fun eq => mem (eq ▸ hz)
      have := atMostOne nd fun i hi j hj => (h i hi).trans (h j hj).symm
      omega)
  omega

theorem fromPairs {r : Relation} {rs cs : List Nat} {hs : List Cell}
    (dx : rs.Nodup) (dy : cs.Nodup) (lx : rs.length = 6) (ly : cs.length = 6)
    (cover : Covers r rs cs hs) (pair : PairedRows hs) : Frame r rs cs := by
  obtain ⟨x,y,a,b,c,d,perm,ne,_,_⟩ := pair
  have info (i) (hi : i ∈ rs) (j) (hj : j ∈ cs) (e : r i j = false) :
      (i=x ∧ (j=a ∨ j=b)) ∨ (i=y ∧ (j=c ∨ j=d)) := by
    have mem := perm.subset (cover i hi j hj e)
    simp at mem
    omega
  refine ⟨dx,dy,by omega,by omega,by omega,?_,?_⟩
  · let t := (rs.erase x).erase y
    have inc : t ⊆ rs := List.Subset.trans (List.erase_subset _ _) (List.erase_subset _ _)
    have l := erase_size rs x
    have m := erase_size (rs.erase x) y
    refine ⟨t,inc,(dx.erase x).erase y,by unfold t; omega,?_⟩
    intro i hi j hj
    have u : i ≠ x := fun h => dx.not_mem_erase (h ▸ List.erase_subset y (rs.erase x) hi)
    have v : i ≠ y := fun h => (dx.erase x).not_mem_erase (h ▸ hi)
    cases e : r i j with
    | true => rfl
    | false => have := info i (inc hi) j hj e; omega
  · intro i hi
    by_cases eq : i = x
    · apply twoMissing dy (by omega) (a := a) (b := b)
      intro j hj e
      have := info i hi j hj e
      omega
    · apply twoMissing dy (by omega) (a := c) (b := d)
      intro j hj e
      have := info i hi j hj e
      omega

theorem frameOfShape {r : Relation} {rs cs : List Nat} (sym : ∀ i j, r i j = r j i)
    (dx : rs.Nodup) (dy : cs.Nodup) (shape : Shape rs.length cs.length (missing r rs cs)) :
    Frame r rs cs ∨ Frame r cs rs := by
  have cover : Covers r rs cs (missing r rs cs) :=
    fun _ hi _ hj e => missing_mem.mpr ⟨hi,hj,e⟩
  rcases shape with ⟨l,w,nil⟩ | ⟨l,w,len⟩ | ⟨l,w,x,y,z,_,eq⟩ | ⟨l,w,pair⟩
  · have full (i) (hi : i ∈ rs) (j) (hj : j ∈ cs) : r i j = true := by
      cases e : r i j with
      | true => rfl
      | false => have := cover i hi j hj e; simp [nil] at this
    left
    refine ⟨dx,dy,by omega,by omega,by omega,⟨rs,List.Subset.refl _,dx,by omega,full⟩,?_⟩
    intro i hi
    rw [List.filter_eq_self.mpr (full i hi)]
    omega
  · obtain ⟨⟨x,y⟩,eq⟩ := List.length_eq_one.mp len
    rw [eq] at cover
    left
    refine ⟨dx,dy,by omega,by omega,by omega,⟨rs.erase x,List.erase_subset _ _,dx.erase _,
      by have := erase_size rs x; omega,?_⟩,?_⟩
    · intro i hi j hj
      have ne : i ≠ x := fun h => dx.not_mem_erase (h ▸ hi)
      cases e : r i j with
      | true => rfl
      | false => have := cover i (List.erase_subset _ _ hi) j hj e; simp [ne] at this
    · intro i hi
      apply oneMissing dy (by omega) (a := y)
      intro j hj e
      have := cover i hi j hj e
      simp at this
      exact this.2
  · rw [eq] at cover
    left
    refine ⟨dx,dy,by omega,by omega,by omega,⟨rs.erase x,List.erase_subset _ _,dx.erase _,
      by have := erase_size rs x; omega,?_⟩,?_⟩
    · intro i hi j hj
      have ne : i ≠ x := fun h => dx.not_mem_erase (h ▸ hi)
      cases e : r i j with
      | true => rfl
      | false => have := cover i (List.erase_subset _ _ hi) j hj e; simp [ne] at this
    · intro i hi
      apply twoMissing dy (by omega) (a := y) (b := z)
      intro j hj e
      have := cover i hi j hj e
      simp at this
      omega
  · rcases pair with a | b
    · exact .inl (fromPairs dx dy l w cover a)
    · right
      refine fromPairs dy dx w l ?_ b
      intro j hj i hi e
      rw [sym] at e
      exact List.mem_map.mpr ⟨(i,j),cover _ hi _ hj e,rfl⟩

end GirthFourteen
