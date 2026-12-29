import Equality

namespace GirthFourteen

def PerfectOn (g : Graph) (s : List Nat) : Prop :=
  ∃ f : Nat → Nat, ∀ x ∈ s, f x ∈ s ∧ f x ∈ g x ∧ f (f x) = x ∧ f x ≠ x

theorem perfectEven {g : Graph} {s : List Nat} (nd : s.Nodup) (hp : PerfectOn g s) :
    ∃ k, s.length = 2*k := by
  generalize eq : s.length = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases s with
    | nil => exact ⟨0,eq.symm⟩
    | cons x l =>
      obtain ⟨f,h⟩ := hp
      obtain ⟨hx,_,inv,ne⟩ := h x (by simp)
      have hy := (List.mem_cons.mp hx).resolve_left ne
      have len := List.length_erase_of_mem hy
      have pos := List.length_pos_of_mem hy
      rw [List.length_cons] at eq
      obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp nd
      have rest : PerfectOn g (l.erase (f x)) := by
        refine ⟨f,?_⟩
        intro z hz
        have mem := List.erase_subset _ _ hz
        obtain ⟨w,e,i,d⟩ := h z (List.mem_cons_of_mem _ mem)
        have u : f z ≠ x := by
          intro a
          rw [a] at i
          exact uniq.not_mem_erase (i.symm ▸ hz)
        have v : f z ≠ f x := by
          intro a
          rw [a,inv] at i
          exact fresh (i.symm ▸ mem)
        exact ⟨(List.mem_erase_of_ne v).mpr ((List.mem_cons.mp w).resolve_left u),e,i,d⟩
      obtain ⟨k,hk⟩ := ih _ (by omega : (l.erase (f x)).length < n) (uniq.erase _) rest rfl
      exact ⟨k+1,by omega⟩

#print axioms perfectEven
end GirthFourteen
