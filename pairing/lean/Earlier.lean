import Structure

namespace GirthFourteen

def evenOrder (m : Nat) := if m ≤ 9 then 2*m+2*(m*m/4) else 10*m-32

theorem earlierMaxima (m : Nat) (lo : 4 ≤ m) (hi : m ≤ 12) :
    Maximum (2*m) (evenOrder m) := by
  unfold evenOrder
  split
  · exact (ceilingIff m lo).mpr (by omega)
  · have pick : m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases pick with rfl | rfl | rfl
    · exact maximum20
    · exact maximum22
    · exact maximum24

theorem earlierPairing {m n : Nat} (lo : 4 ≤ m) (hi : m ≤ 12)
    (max : Maximum (2*m) n) {g : Graph} (ok : Eligible g n (2*m))
    (s : List Nat) (dom : Dominates g n s) (budget : s.length ≤ 2*m) :
    s.length = 2*m ∧ Paired g s := by
  obtain ⟨_,eg⟩ := (earlierMaxima m lo hi).1
  have eq := Nat.le_antisymm ((earlierMaxima m lo hi).2 _ _ ok) (max.2 _ _ eg)
  unfold evenOrder at eq
  split at eq
  · obtain ⟨c,p,b,⟨F⟩⟩ := pack ok dom
    have size := Nat.le_trans F.sets.size budget
    obtain ⟨e,he⟩ := twiceArcs F.edge_sym F.irreflexive (p++b)
    rw [← doubled F.quotient] at he
    have cap := linkBound F.quotient size he
    have order := F.order
    have floor := squareFloor m
    have nil : b = [] := by simpa using (show b.length = 0 by omega)
    subst b
    exact ⟨by omega,F.matching (F.exactCover (by omega))⟩
  · obtain ⟨len,paired,_⟩ := structureAtMaximum ok (by omega) hi (by omega) s dom budget
    exact ⟨len,paired⟩

#print axioms earlierMaxima
#print axioms earlierPairing
end GirthFourteen
