import Agreements
namespace GirthFourteen
set_option maxHeartbeats 5000000
theorem refined {r : Relation} {p b : List Nat} (q : QuotientData r p b) :
    ∃ a d : List Nat, p.length = a.length + d.length ∧
      a.Sublist p ∧ d.Sublist p ∧
      twiceLinks r p b + b.length ≤ 2*(a.length*(d.length+b.length)) + b.length*b.length ∧
      arcs r p p ≤ arcs r a d + a.length*d.length ∧
      arcs r b p ≤ a.length*b.length ∧ p.Perm (a++d) := by
  by_cases h : p ++ b = []
  · simp at h
    exact ⟨[], [], by simp [h.1,h.2,twiceLinks,arcs]⟩
  obtain ⟨z,hz,hmax⟩ := apex (fun x => (p.filter (r x)).length) (p ++ b) h
  let a := p.filter (r z)
  let d := p.filter fun x => !r z x
  refine ⟨a, d, size_split (r z) p, List.filter_sublist _, List.filter_sublist _, ?_⟩
  have zero : arcs r a a ≤ 0 * a.length := by
    apply arcs_le
    intro x hx
    obtain ⟨hx, ex⟩ := List.mem_filter.mp hx
    have e : a.filter (r x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      obtain ⟨hy, ey⟩ := List.mem_filter.mp hy
      simp [q.triangles z hz x hx y hy ex ey]
    rw [e]
    exact Nat.le_refl _
  have small : arcs r d p ≤ a.length * d.length := by
    apply arcs_le
    exact fun x hx => hmax x (List.mem_append.mpr (.inl (List.mem_filter.mp hx).1))
  have cross : arcs r b p ≤ a.length * b.length := by
    apply arcs_le
    exact fun x hx => hmax x (List.mem_append.mpr (.inr hx))
  have large : arcs r b b + b.length ≤ b.length * b.length := by
    cases b with
    | nil => simp [arcs]
    | cons u us =>
      have ub : arcs r (u::us) (u::us) ≤ us.length * (u::us).length := by
        apply arcs_le
        intro x hx
        have lt := List.length_filter_lt_length_iff_exists.mpr
          (show ∃ y ∈ u::us, ¬r x y = true from ⟨x,hx,by simp [q.loopless]⟩)
        simp only [List.length_cons] at lt
        omega
      rw [List.length_cons, Nat.succ_mul]
      exact Nat.add_le_add_right ub _
  have part (xs : List Nat) : arcs r p xs = arcs r a xs + arcs r d xs :=
    arcs_split r (r z) p xs
  have pa := part a
  have pd := part d
  rw [arcs_swap q.sym p a] at pa
  rw [arcs_swap q.sym p d, arcs_swap q.sym a d] at pd
  unfold twiceLinks
  rw [part p, Nat.mul_add a.length, arcs_swap q.sym a d]
  exact ⟨by omega,by omega,cross,splitFilter _ _⟩

theorem smallPairs {p : List Nat} {r m : Relation} (q : QuotientData r p [])
    (nd : p.Nodup) (law : Marked r m p) (lo : 11 ≤ p.length) (hi : p.length ≤ 12) :
    arcs r p p + 54 ≤ 10*p.length := by
  by_cases dense : 8*p.length ≤ arcs r p p + 32
  · obtain ⟨a,d,perm,_,_,eq⟩ := denseBipartite q (by omega) hi dense
    have size := perm.length_eq
    rw [List.length_append] at size
    have ha := (perm.nodup nd).sublist (List.sublist_append_left a d)
    have hd := (perm.nodup nd).sublist (List.sublist_append_right a d)
    have ua : a ⊆ p := fun _ h => perm.symm.subset (List.mem_append.mpr (.inl h))
    have ud : d ⊆ p := fun _ h => perm.symm.subset (List.mem_append.mpr (.inr h))
    have x := rectangleLimit q.sym law ha hd ua ud
    have y := rectangleLimit q.sym law hd ha ud ua
    have cap : arcs r a d ≤ d.length*a.length := arcs_le fun _ _ => List.length_filter_le _ _
    rw [arcs_swap q.sym d a] at x
    have num : ∀ i j : Fin 13, 11 ≤ i.val+j.val → i.val+j.val ≤ 12 →
        4*(i.val+j.val) ≤ j.val*i.val+16 →
        (i.val*i.val+6*j.val+54 ≤ 10*(i.val+j.val)+i.val+1 ∨
         j.val*j.val+6*i.val+54 ≤ 10*(i.val+j.val)+j.val+1 ∨
         j.val*i.val+16 ≤ 4*(i.val+j.val)) := by decide +kernel
    have pick := num ⟨a.length,by omega⟩ ⟨d.length,by omega⟩
      (by simp; omega) (by simp; omega) (by simp; omega)
    simp only at pick
    omega
  · omega

def budgetOrder (r : Nat) := if r ≤ 23 then (r/2)*(r/2)/4 else if r = 25 then 34 else 36

set_option synthInstance.maxSize 8192 in
theorem casesNum : ∀ a d b : Fin 14,
    let k := a.val+d.val+b.val
    let x := 2*k+b.val
    let t := 2*(budgetOrder (if x < 25 then 2*(x/2)+1 else x)+1)
    x ≤ 26 → t+k ≤ k*k → t+b.val ≤ 2*(a.val*(d.val+b.val))+b.val*b.val →
    (x = 24 ∧ b.val = 0) ∨ (x = 26 ∧ b.val = 0) ∨
    (x = 25 ∧ b.val = 1 ∧ a.val ≤ 7) ∨
    (x = 26 ∧ b.val = 2 ∧ a.val = 6) ∨
    (d.val = 0 ∧ ((a.val = 2 ∧ b.val = 7) ∨ (a.val = 5 ∧ b.val = 5) ∨
      (a.val = 4 ∧ b.val = 6))) := by
  simp only
  decide +kernel

theorem smaller : ∀ x r : Fin 27, x.val ≤ r.val → (r.val%2 = 1 ∨ r.val = 26) →
    budgetOrder (if x.val < 25 then 2*(x.val/2)+1 else x.val) ≤ budgetOrder r.val := by
  decide +kernel

theorem colorsBound {p b : List Nat} {r m : Relation} (q : QuotientData r p b)
    (colors : TriangleMarks r m p b) :
    2*arcs r b b ≤ b.length*b.length ∨ arcs r p b ≤ (b.length-1)*p.length := by
  by_cases h : ∃ u ∈ p, ∀ v ∈ b, r u v = true
  · obtain ⟨u,hu,all⟩ := h
    exact .inl (colourCap q.sym (m u) fun x hx y hy => colors u hu x hx y hy (all _ hx) (all _ hy))
  right
  apply arcs_le
  intro u hu
  have ne : b.filter (r u) ≠ b := fun he => h ⟨u,hu,List.filter_eq_self.mp he⟩
  have sub := List.filter_sublist (p := r u) b
  have le := List.length_filter_le (r u) b
  have diff : (b.filter (r u)).length ≠ b.length := fun eq => ne (sub.eq_of_length eq)
  omega

theorem mixedCases {p b : List Nat} {r m : Relation} {z : Nat} (q : QuotientData r p b)
    (hp : p.Nodup) (law : Marked r m p) (colors : TriangleMarks r m p b)
    (sz : 2*(p.length+b.length)+b.length ≤ z) (hi : z ≤ 26) (odd : z%2 = 1 ∨ z = 26)
    (dense : 2*(budgetOrder z + 1) ≤ twiceLinks r p b) :
    (b = [] ∧ p.length = 13) ∨
    (b.length = 2 ∧ p.length = 10 ∧ 74 ≤ twiceLinks r p b ∧
      ∃ a d : List Nat, p.Perm (a++d) ∧ a.length = 6 ∧ d.length = 4 ∧
        24 ≤ arcs r a d ∧ 12 ≤ arcs r b p ∧ 2 ≤ arcs r b b) := by
  obtain ⟨a,d,card,sa,sd,bound,rest,cross,perm⟩ := refined q
  have q0 : QuotientData r p [] := ⟨q.sym,q.loopless,fun i hi =>
    q.triangles i (List.mem_append.mpr (.inl (by simpa using hi)))⟩
  have cap := cliqueMixed q
  have big := cliqueLimit q.loopless b
  have grid := rectangleLimit q.sym law (hp.sublist sd) (hp.sublist sa) sd.subset sa.subset
  have ad : arcs r a d ≤ d.length*a.length := arcs_le fun _ _ => List.length_filter_le _ _
  rw [card] at sz cap
  have sm := smaller ⟨2*(a.length+d.length+b.length)+b.length,by omega⟩ ⟨z,by omega⟩ sz odd
  simp only at sm
  have pick := casesNum ⟨a.length,by omega⟩ ⟨d.length,by omega⟩ ⟨b.length,by omega⟩
    (by simp; omega) (by simp; omega) (by simp; omega)
  simp only at pick
  have z25 : 25 ≤ z → 34 ≤ budgetOrder z := by
    intro hz
    unfold budgetOrder
    split <;> try omega
    split <;> omega
  have z26 : 26 ≤ z → budgetOrder z = 36 := by
    intro hz
    rw [show z = 26 from by omega]; decide
  rcases pick with ⟨s,h⟩ | ⟨s,h⟩ | ⟨s,h,l⟩ | ⟨s,h,l⟩ | ⟨hd,t⟩
  · have := smallPairs q0 hp law (by omega) (by omega)
    have := z25 (by omega)
    simp [twiceLinks,show b = [] by simpa using h,arcs] at dense
    omega
  · exact .inl ⟨by simpa using h,by omega⟩
  · have := smallPairs q0 hp law (by omega) (by omega)
    have := z25 (by omega)
    unfold twiceLinks at dense
    rw [h] at cross big
    by_cases ha : a.length = 7
    · rw [show d.length = 4 by omega,ha] at grid rest
      omega
    · omega
  · have := z26 (by omega)
    right
    refine ⟨h,by omega,by omega,a,d,perm,l,by omega,?_⟩
    unfold twiceLinks at dense
    rw [h] at cross big
    have hd : d.length = 4 := by omega
    rw [l,hd] at rest ad
    rw [l] at cross
    omega
  · have col := colorsBound q colors
    rw [arcs_swap q.sym p b] at col
    rw [hd] at ad rest
    unfold twiceLinks at dense
    rcases t with ⟨a',b'⟩|⟨a',b'⟩|⟨a',b'⟩ <;>
      rw [b',card,a',hd] at col <;> rw [a',b'] at cross <;> rw [b'] at big <;>
      rw [a'] at ad rest <;> have := z25 (by omega) <;> try have := z26 (by omega)
    all_goals omega

#print axioms mixedCases
end GirthFourteen
