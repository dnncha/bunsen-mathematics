import Balance

namespace GirthFourteen

theorem atMostOne {l : List Nat} (nd : l.Nodup) (h : ∀ i ∈ l, ∀ j ∈ l, i = j) :
    l.length ≤ 1 := by
  match l with
  | [] | [_] => simp
  | i::j::t =>
    have eq := h i (by simp) j (by simp)
    exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))

theorem twoDistinct {l : List Nat} (nd : l.Nodup) (len : 2 ≤ l.length) :
    ∃ i ∈ l, ∃ j ∈ l, i ≠ j := by
  match l with
  | [] | [_] => simp at len
  | i::j::t =>
    exact ⟨i,by simp,j,by simp,fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])⟩

def RichSide (r m : Relation) (rs cs : List Nat) :=
  ∀ x ∈ rs, ∀ v, ∃ y ∈ cs, ∃ z ∈ cs, y ≠ z ∧ r x y = true ∧ r x z = true ∧
    m x y = v ∧ m x z = v

namespace Core
variable {r m : Relation} {rs cs : List Nat} {f : Nat → Nat} (h : Core r m rs cs f)

include h in
theorem fourNodup : (four f).Nodup := by
  have ne (i j : Nat) (a : i < 4) (b : j < 4) (c : i < j) : f i ≠ f j :=
    fun e => Nat.ne_of_lt c (h.inj _ a _ b e)
  simp [four,ne 0 1 (by decide) (by decide) (by decide),
    ne 0 2 (by decide) (by decide) (by decide),ne 0 3 (by decide) (by decide) (by decide),
    ne 1 2 (by decide) (by decide) (by decide),ne 1 3 (by decide) (by decide) (by decide),
    ne 2 3 (by decide) (by decide) (by decide)]

include h in
theorem fourMem {x : Nat} (hx : x ∈ four f) : x ∈ rs ∧ ∀ z ∈ cs, r x z = true := by
  simp [four] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨h.mem 0 (by decide),h.full 0 (by decide)⟩
  · exact ⟨h.mem 1 (by decide),h.full 1 (by decide)⟩
  · exact ⟨h.mem 2 (by decide),h.full 2 (by decide)⟩
  · exact ⟨h.mem 3 (by decide),h.full 3 (by decide)⟩

include h in
theorem richCols (sym : ∀ i j, r i j = r j i) (nd : cs.Nodup) (len : 5 ≤ cs.length) :
    RichSide r m cs rs := by
  intro x hx v
  obtain ⟨y,hy,z,hz,ne⟩ := twoDistinct (h.fourNodup.sublist (List.filter_sublist _))
    (h.twoEach nd len hx v)
  obtain ⟨a,b⟩ := List.mem_filter.mp hy
  obtain ⟨c,d⟩ := List.mem_filter.mp hz
  exact ⟨y,(h.fourMem a).1,z,(h.fourMem c).1,ne,
    (sym _ _).trans ((h.fourMem a).2 _ hx),(sym _ _).trans ((h.fourMem c).2 _ hx),
    beq_iff_eq.mp b,beq_iff_eq.mp d⟩

include h in
theorem richRows (nd : cs.Nodup) (len : 5 ≤ cs.length)
    (degree : ∀ x ∈ rs, 4 ≤ (cs.filter (r x)).length) : RichSide r m rs cs := by
  intro x hx v
  let l := cs.filter (r x)
  let t := l.filter (fun y => !(m x y == v))
  let good := l.filter (fun y => m x y == v)
  have st : l.length = good.length + t.length := size_split (fun y => m x y == v) l
  have dl : l.Nodup := nd.sublist (List.filter_sublist _)
  have dt : t.Nodup := dl.sublist (List.filter_sublist _)
  have info (u : Nat) (hu : u ∈ t) : u ∈ cs ∧ r x u = true ∧ m x u ≠ v := by
    simpa [t,l,and_assoc,and_left_comm,and_comm] using hu
  let agree := fun y i => m y i == m y x
  have lower : 2*t.length ≤ arcs agree t (four f) :=
    arcs_lower fun y hy => h.twoEach nd len (info _ hy).1 (m y x)
  have upper (a : List Nat) (sub : a ⊆ four f) (no : x ∉ a) :
      arcs (Flipped agree) a t ≤ 1*a.length := by
    apply arcs_le
    intro i hi
    have ne : x ≠ i := fun e => no (e.symm ▸ hi)
    have full := h.fourMem (sub hi)
    apply atMostOne (dt.sublist (List.filter_sublist _))
    intro y hy z hz
    obtain ⟨hy,ay⟩ := List.mem_filter.mp hy
    obtain ⟨hz,az⟩ := List.mem_filter.mp hz
    obtain ⟨cy,ry,my⟩ := info _ hy
    obtain ⟨cz,rz,mz⟩ := info _ hz
    by_cases e : y = z
    · exact e
    have rule := h.law x hx i full.1 y cy z cz ne e ry rz (full.2 _ cy) (full.2 _ cz)
    have same : m x y = m x z := by
      cases v <;> cases a : m x y <;> cases b : m x z <;> simp_all
    have a : m y i = m y x := beq_iff_eq.mp ay
    have b : m z i = m z x := beq_iff_eq.mp az
    rw [same,a,b] at rule
    cases m i y <;> cases m i z <;> simp [changes,bne_self] at rule
  rw [flipArcs] at lower
  have low : 2 ≤ good.length := by
    by_cases mem : x ∈ four f
    · have eq : l = cs := List.filter_eq_self.mpr (h.fourMem mem).2
      rw [eq] at st
      have ub := upper ((four f).erase x) (List.erase_subset _ _) h.fourNodup.not_mem_erase
      rw [arcsPerm _ (List.perm_cons_erase mem),arcs] at lower
      rw [List.length_erase_of_mem mem] at ub
      have fourLen : (four f).length = 4 := rfl
      have cap := List.length_filter_le (Flipped agree x) t
      omega
    · have ub := upper _ (List.Subset.refl _) mem
      have fourLen : (four f).length = 4 := rfl
      have deg : 4 ≤ l.length := degree x hx
      omega
  obtain ⟨y,hy,z,hz,ne⟩ := twoDistinct (dl.sublist (List.filter_sublist _)) low
  obtain ⟨my,ey⟩ := List.mem_filter.mp hy
  obtain ⟨mz,ez⟩ := List.mem_filter.mp hz
  exact ⟨y,(List.mem_filter.mp my).1,z,(List.mem_filter.mp mz).1,ne,
    (List.mem_filter.mp my).2,(List.mem_filter.mp mz).2,beq_iff_eq.mp ey,beq_iff_eq.mp ez⟩

end Core
end GirthFourteen
