import Agreements

namespace GirthFourteen.Packing
set_option maxHeartbeats 1500000
variable {g : Graph} {n : Nat} {s : List Nat} {c : Nat → Nat} {p b : List Nat}
  (F : Packing g n s c p b)

include F in
theorem fiberCap : 2*p.length + arcs (fiber c) b s ≤ s.length := by
  have low : 2 * p.length ≤ arcs (fiber c) p s := by
    apply arcs_lower
    intro z hz
    obtain ⟨sel,fix⟩ := (F.sets.centers z).mp (List.mem_append.mpr (.inl hz))
    obtain ⟨y,hy,ne,cy⟩ := F.star.leaf z sel fix
    exact twoMem (x := y) (y := z) (by simp [fiber,hy,cy]) (by simp [fiber,sel,fix]) ne
  have count : arcs (Flipped (fiber c)) s (p++b) ≤ 1*s.length := by
    apply arcs_le
    intro x _
    let l := (p++b).filter (Flipped (fiber c) x)
    have nd : l.Nodup := F.sets.unique.sublist (List.filter_sublist _)
    have all (y : Nat) (hy : y ∈ l) : c x = y :=
      beq_iff_eq.mp (List.mem_filter.mp hy).2
    change l.length ≤ 1
    generalize l = v at *
    cases v with
    | nil => decide
    | cons a t =>
      cases t with
      | nil => simp
      | cons z zs =>
        have eq := (all a (by simp)).symm.trans (all z (by simp))
        exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))
  rw [← flipArcs,arcsAppend] at count
  omega

theorem forcedLeaf {i j k : Nat} (hk : k ∈ p)
    (ij : F.edge i j = true) (ik : F.edge i k = true) (jk : F.edge j k = true) :
    F.anchor (F.tip i j) ≠ i ∧ F.anchor (F.tip i k) ≠ i ∧
    F.anchor (F.tip i k) ≠ F.anchor (F.tip i j) := by
  have far (w : Walk F.Tree (F.tip i j) (F.tip i k) 3) : False := by
    have := F.triangle ij ik (F.rev jk) w (F.pairStep hk (F.rev ik) (F.rev jk))
      (F.shortStep jk (F.rev ij))
    omega
  have a := F.tips ij
  have d := F.tips ik
  have left := F.branch _ a.1.1
  have right := (F.branch _ d.1.1).reverse F.treeSym
  have u := F.center _ a.1.1
  have v := (F.center _ d.1.1).reverse F.treeSym
  rw [a.2.1] at u
  rw [d.2.1] at v
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [h] at left
    exact far (left.join v)
  · rw [h] at right
    exact far (u.join right)
  · rw [h] at right
    exact far ((left.join right).mono (by decide))

theorem leafStep {i j k l : Nat} (hi : i ∈ b) (hk : k ∈ p) (hl : l ∈ p)
    (small : (s.filter (fiber c i)).length ≤ 3) (ij : F.edge i j = true)
    (ik : F.edge i k = true) (jk : F.edge j k = true)
    (il : F.edge i l = true) (jl : F.edge j l = true) :
    Walk F.Tree (F.tip i k) (F.tip i l) (2 + if F.mark i k = F.mark i l then 0 else 1) := by
  have mem {w : Nat} (e : F.edge i w = true) :
      F.anchor (F.tip i w) ∈ s.filter (fiber c i) := by
    have f := F.tips e
    exact List.mem_filter.mpr ⟨F.selected _ f.1.1,beq_iff_eq.mpr f.2.1⟩
  have z := (F.sets.centers i).mp (List.mem_append.mpr (.inr hi))
  have inS : i ∈ s.filter (fiber c i) := by simp [fiber,z]
  obtain ⟨u,v,w⟩ := F.forcedLeaf hk ij ik jk
  obtain ⟨_,x,y⟩ := F.forcedLeaf hl ij il jl
  have len := List.length_erase_of_mem inS
  have eq := shortList ((List.mem_erase_of_ne v).mpr (mem ik))
    ((List.mem_erase_of_ne x).mpr (mem il)) ((List.mem_erase_of_ne u).mpr (mem ij))
    (by omega) w y
  have left := F.branch _ (F.tips ik).1.1
  rw [eq] at left
  exact (left.join ((F.branch _ (F.tips il).1.1).reverse F.treeSym)).mono (by omega)

theorem starSquare {i j : Nat} {a d : List Nat} (hi : i ∈ b) (fresh : i ∉ d)
    (small : (s.filter (fiber c i)).length ≤ 3) (xy : F.edge i j = true)
    (da : a.Nodup) (dd : d.Nodup) (sa : a ⊆ p) (sd : d ⊆ p)
    (la : a.length = 6) (ld : d.length = 4)
    (adj : ∀ u ∈ d, ∀ v ∈ a, F.edge u v = true)
    (ei : ∀ v ∈ a, F.edge i v = true) (ej : ∀ v ∈ a, F.edge j v = true) : False := by
  have row {u k l : Nat} (hu : u ∈ i::d) (hk : k ∈ a) (hl : l ∈ a)
      (uk : F.edge u k = true) (ul : F.edge u l = true) :
      Walk F.Tree (F.tip u k) (F.tip u l) (2 + if F.mark u k = F.mark u l then 0 else 1) := by
    rcases List.mem_cons.mp hu with rfl | h
    · exact F.leafStep hi (sa hk) (sa hl) small xy uk (ej _ hk) ul (ej _ hl)
    · exact F.pairWalk (sd h) uk ul
  have all (u : Nat) (hu : u ∈ i::d) : ∀ v ∈ a, F.edge u v = true := by
    rcases List.mem_cons.mp hu with rfl | h
    · exact ei
    · exact adj _ h
  obtain ⟨f,hf,fi⟩ := pickFive (List.Sublist.refl _) (by simp [ld]) (List.nodup_cons.mpr ⟨fresh,dd⟩)
  obtain ⟨h,hh,gi⟩ := pickFive (List.Sublist.refl _) (by omega) da
  apply noK55 (fun i j => F.mark (f i) (h j)) (fun i j => F.mark (h j) (f i))
  intro x y z t lt gt
  have ik := all _ (hf x) _ (hh z)
  have il := all _ (hf x) _ (hh t)
  have jk := all _ (hf y) _ (hh z)
  have jl := all _ (hf y) _ (hh t)
  have e := (F.tips ik).1
  have lift := fun x y => F.avoid (i := x) (j := y) e
  have u := (row (hf x) (hh z) (hh t) ik il).map lift
  have v := (F.pairWalk (sa (hh t)) (F.rev il) (F.rev jl)).map lift
  have w := ((row (hf y) (hh z) (hh t) jk jl).reverse F.treeSym).map lift
  have z' := ((F.pairWalk (sa (hh z)) (F.rev ik) (F.rev jk)).reverse F.treeSym).map lift
  have one := F.crossStep ik il (.inr (gi _ _ gt))
  have two := F.crossStep ik (F.rev jl) (.inl (F.different il))
  have three := F.crossStep ik jk (.inl (fi _ _ lt))
  have path := ((((((u.join one).join v).join two).join w).join three).join z')
  have := detour F.simple F.girth e.1 e.2.1 path
  simp only [gap]
  omega

end GirthFourteen.Packing

namespace GirthFourteen.Packing
set_option maxHeartbeats 1800000

theorem noTwoStars {g n s c p b} (F : Packing g n s c p b) (sz : s.length ≤ 26)
    (hb : b.length = 2) (hp : p.length = 10)
    {a d : List Nat} (perm : p.Perm (a++d)) (la : a.length = 6) (ld : d.length = 4)
    (dense : 24 ≤ arcs F.edge a d) (cross : 12 ≤ arcs F.edge b p)
    (both : 2 ≤ arcs F.edge b b) : False := by
  have da := (perm.nodup (F.sets.unique.sublist (List.sublist_append_left p b))).sublist
    (List.sublist_append_left a d)
  have dd := (perm.nodup (F.sets.unique.sublist (List.sublist_append_left p b))).sublist
    (List.sublist_append_right a d)
  have sa : a ⊆ p := fun _ h => perm.symm.subset (List.mem_append.mpr (.inl h))
  have sd : d ⊆ p := fun _ h => perm.symm.subset (List.mem_append.mpr (.inr h))
  have adj := full (r := F.edge) (a := a) (d := d) (by rw [la,ld]; omega)
  have rev (u : Nat) (hu : u ∈ d) (v : Nat) (hv : v ∈ a) := F.rev (adj v hv u hu)
  have count (z : Nat) (hz : z ∈ b) :
      (p.filter (F.edge z)).length ≤ 6 ∧
      (6 ≤ (p.filter (F.edge z)).length → ∀ v ∈ a, F.edge z v = true) := by
    have split := (perm.filter (F.edge z)).length_eq
    rw [List.filter_append,List.length_append] at split
    by_cases h : ∃ w ∈ d, F.edge z w = true
    · obtain ⟨w,hw,zw⟩ := h
      have empty : a.filter (F.edge z) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro v hv zv
        have := F.quotient.triangles z (by simp [hz]) w (sd hw) v (sa hv) zw zv
        simp [rev _ hw _ hv] at this
      rw [empty,List.length_nil] at split
      have := List.length_filter_le (F.edge z) d
      omega
    · have empty : d.filter (F.edge z) = [] :=
        List.filter_eq_nil_iff.mpr (fun w hw e => h ⟨w,hw,e⟩)
      rw [empty,List.length_nil] at split
      have := List.length_filter_le (F.edge z) a
      refine ⟨by omega,fun he => List.filter_eq_self.mp ?_⟩
      exact (List.filter_sublist a).eq_of_length (by omega)
  have cap := F.fiberCap
  have fresh (x : Nat) (hx : x ∈ b) : x ∉ d := fun h =>
    (List.pairwise_append.mp F.sets.unique).2.2 x (sd h) x hx rfl
  match b with
  | [] | [_] | _::_::_::_ => simp at hb
  | [x,y] =>
    have hx : x ∈ [x,y] := by simp
    have hy : y ∈ [x,y] := by simp
    have xy : F.edge x y = true := by
      cases h : F.edge x y with
      | true => rfl
      | false =>
        have yx := (F.edge_sym y x).trans h
        simp [arcs,F.irreflexive,h,yx] at both
    have u := count _ hx
    have v := count _ hy
    simp only [arcs] at cross cap
    have ux := u.2 (by omega)
    have vy := v.2 (by omega)
    by_cases small : (s.filter (fiber c x)).length ≤ 3
    · exact F.starSquare hx (fresh _ hx) small xy da dd sa sd la ld rev ux vy
    · exact F.starSquare hy (fresh _ hy) (by omega) (F.rev xy) da dd sa sd la ld rev vy ux

#print axioms noTwoStars
end GirthFourteen.Packing
