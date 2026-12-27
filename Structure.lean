import Theorem
import Recognize

namespace GirthFourteen

theorem structureAtMaximum {g : Graph} {n m : Nat} (h : Eligible g n (2*m))
    (lo : 9 ≤ m) (hi : m ≤ 12) (eq : n+32 = 10*m)
    (s : List Nat) (dom : Dominates g n s) (budget : s.length ≤ 2*m) :
    s.length = 2*m ∧ Paired g s ∧ (∀ x < n, x ∉ s → (g x).length = 2) ∧
    ∃ c p, ∃ F : Packing g n s c p [], p.length = m ∧
      ExtremalCut F.edge p ∧ F.Exhausts ∧ Marked F.edge F.mark p := by
  obtain ⟨c,p,b,⟨F⟩⟩ := pack h dom
  obtain ⟨size,nil,len,shape,full⟩ := (F.sharp budget lo hi).2 (by omega)
  subst b
  exact ⟨size,F.matching full,fun _ hx no => F.outsideDegree full hx no,
    c,p,F,len,shape,full,F.labels⟩

#print axioms structureAtMaximum

theorem degreeCriterion {g : Graph} {n m : Nat} (h : Eligible g n (2*m))
    (lo : 9 ≤ m) (hi : m ≤ 12) (eq : n+32 = 10*m)
    (s : List Nat) (dom : Dominates g n s) (budget : s.length ≤ 2*m) :
    ∀ x < n, x ∈ s ↔ 3 ≤ (g x).length := by
  obtain ⟨_,_,out,c,p,F,_,⟨a,d,perm,_,_,shape,_⟩,full,_⟩ :=
    structureAtMaximum h lo hi eq s dom budget
  have nd : p.Nodup := by simpa using F.sets.unique
  have da := (perm.nodup nd).sublist (List.sublist_append_left a d)
  have dd := (perm.nodup nd).sublist (List.sublist_append_right a d)
  have rich : RichPairs F.edge F.mark p := by
    rcases frameOfShape F.edge_sym da dd shape with fr | fr
    · exact richFrame F.edge_sym F.law fr perm
    · exact richFrame F.edge_sym F.law fr (perm.trans List.perm_append_comm)
  intro x hx
  refine ⟨fun sel => F.high full rich sel,?_⟩
  intro high
  by_cases sel : x ∈ s
  · exact sel
  · have := out x hx sel; omega

theorem uniqueAtMaximum {g : Graph} {n m : Nat} (h : Eligible g n (2*m))
    (lo : 9 ≤ m) (hi : m ≤ 12) (eq : n+32 = 10*m) :
    ∃ s, Dominates g n s ∧ s.length = 2*m ∧ Paired g s ∧
      ∀ t, Dominates g n t → t.length ≤ 2*m → t.Perm s := by
  obtain ⟨s,dom,budget⟩ := h.total
  obtain ⟨len,paired,_⟩ := structureAtMaximum h lo hi eq s dom budget
  refine ⟨s,dom,len,paired,?_⟩
  intro t dt bt
  have lt := (structureAtMaximum h lo hi eq t dt bt).1
  refine exhaust dt.1 ?_ (by omega)
  intro x hx
  have vx := List.mem_range.mp (dt.2.1 hx)
  exact (degreeCriterion h lo hi eq s dom budget x vx).mpr
    ((degreeCriterion h lo hi eq t dt bt x vx).mp hx)

#print axioms degreeCriterion
#print axioms uniqueAtMaximum

end GirthFourteen
