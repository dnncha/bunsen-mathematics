import Dense

namespace GirthFourteen

theorem cliqueLimit {r : Relation} (loop : ∀ i, r i i = false) (a : List Nat) :
    arcs r a a + a.length ≤ a.length*a.length := by
  cases a with
  | nil => simp [arcs]
  | cons u us =>
    have ub : arcs r (u::us) (u::us) ≤ us.length * (u::us).length := by
      apply arcs_le
      intro x hx
      have lt := List.length_filter_lt_length_iff_exists.mpr
        (show ∃ y ∈ u::us, ¬r x y = true from ⟨x,hx,by simp [loop]⟩)
      simp only [List.length_cons] at lt
      omega
    rw [List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add_right ub _

theorem cliqueMixed {r : Relation} {p b : List Nat} (q : QuotientData r p b) :
    twiceLinks r p b + (p.length+b.length) ≤ (p.length+b.length)*(p.length+b.length) := by
  have cap := cliqueLimit q.loopless (p++b)
  rw [List.length_append,arcsAppend,arcs_swap q.sym p (p++b),
    arcs_swap q.sym b (p++b),arcsAppend,arcsAppend,arcs_swap q.sym p b] at cap
  unfold twiceLinks
  omega

set_option synthInstance.maxSize 8192 in
theorem numericCases : ∀ a d b m : Fin 13,
    let k := a.val+d.val+b.val
    9 ≤ m.val → 2*k+b.val ≤ 2*m.val →
    8*m.val+k ≤ k*k+32 →
    8*m.val+b.val ≤ 2*(a.val*(d.val+b.val))+b.val*b.val+32 →
    (b.val = 0 ∧ k = m.val) ∨
    (m.val = 12 ∧ b.val = 6 ∧ a.val = 3 ∧ d.val = 0) := by
  simp only
  decide +kernel

def TriangleMarks (r mark : Relation) (p b : List Nat) :=
  ∀ u ∈ p, ∀ x ∈ b, ∀ y ∈ b, r u x = true → r u y = true → r x y = true →
    mark u x ≠ mark u y

theorem colourCap {r : Relation} {b : List Nat} (sym : ∀ i j, r i j = r j i)
    (c : Nat → Bool) (diff : ∀ x ∈ b, ∀ y ∈ b, r x y = true → c x ≠ c y) :
    2*arcs r b b ≤ b.length*b.length := by
  let a := b.filter c
  let d := b.filter fun x => !c x
  have stable (s : List Nat) (val : Bool) (h : ∀ x ∈ s, x ∈ b ∧ c x = val) :
      Stable r s := by
    intro x hx y hy
    cases e : r x y with
    | false => rfl
    | true =>
      exact False.elim (diff _ (h x hx).1 _ (h y hy).1 e ((h x hx).2.trans (h y hy).2.symm))
  have sa : Stable r a := stable a true (fun _ hx => List.mem_filter.mp hx)
  have sd : Stable r d := stable d false (fun _ hx => by simpa [d] using hx)
  have split (t : List Nat) : arcs r b t = arcs r a t + arcs r d t := arcs_split r c b t
  have le : arcs r a d ≤ d.length*a.length := arcs_le fun _ _ => List.length_filter_le _ _
  have bound := productBound d.length a.length
  have len : b.length = a.length+d.length := size_split c b
  rw [Nat.add_comm] at bound
  rw [split b,arcs_swap sym a b,arcs_swap sym d b,split a,split d,stableZero sa,
    stableZero sd,arcs_swap sym d a,len]
  omega

theorem onlyPairs {r mark : Relation} {p b : List Nat} {m : Nat}
    (q : QuotientData r p b) (sz : 2*(p.length+b.length)+b.length ≤ 2*m)
    (labels : TriangleMarks r mark p b) (lo : 9 ≤ m) (hi : m ≤ 12)
    (dense : 8*m ≤ twiceLinks r p b + 32) : b = [] ∧ p.length = m := by
  obtain ⟨a,d,card,_,_,bound,rest⟩ := countMixed q
  have cap := cliqueMixed q
  rw [card] at sz cap
  have cases' := numericCases ⟨a.length,by omega⟩ ⟨d.length,by omega⟩
    ⟨b.length,by omega⟩ ⟨m,by omega⟩ lo sz (by simp; omega) (by simp; omega)
  simp only at cases'
  rcases cases' with ⟨hb,hk⟩ | ⟨hm,hb,ha,hd⟩
  · exact ⟨by simpa using hb, by omega⟩
  have nil : d = [] := by simpa using hd
  rw [arcs_swap q.sym a d,nil,arcs,List.length_nil,Nat.mul_zero] at rest
  have big := cliqueLimit q.loopless b
  have cross : arcs r p b ≤ b.length*p.length := arcs_le fun _ _ => List.length_filter_le _ _
  rw [hb] at big cross
  unfold twiceLinks at dense
  rw [arcs_swap q.sym b p] at dense
  have all : ∃ u ∈ p, ∀ v ∈ b, r u v = true := by
    apply Classical.byContradiction
    intro no
    have low : arcs r p b ≤ 5*p.length := by
      apply arcs_le
      intro u hu
      have ne : b.filter (r u) ≠ b := fun he => no ⟨u,hu,List.filter_eq_self.mp he⟩
      have sub := List.filter_sublist (p := r u) b
      have le := List.length_filter_le (r u) b
      have diff : (b.filter (r u)).length ≠ b.length := fun eq => ne (sub.eq_of_length eq)
      omega
    omega
  obtain ⟨u,hu,fullRow⟩ := all
  have col := colourCap (b := b) q.sym (mark u) fun x hx y hy =>
    labels u hu x hx y hy (fullRow _ hx) (fullRow _ hy)
  rw [hb] at col
  omega

#print axioms onlyPairs

end GirthFourteen
