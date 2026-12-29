import Earlier
import Pairing
import Upper

namespace GirthFourteen

theorem attain {g n r} (h : Eligible g n r) (le : r ≤ 26) (ok : r%2 = 1 ∨ r = 26)
    (eq : r+2*budgetOrder r = n) : Maximum r n :=
  ⟨⟨g,h⟩,fun _ _ hg => Nat.le_trans (upperBound hg le ok) (Nat.le_of_eq eq)⟩

theorem oddRange (m : Nat) (lo : 4 ≤ m) (hi : m ≤ 11) :
    Maximum (2*m+1) (2*m+1+2*(m*m/4)) := by
  have cases' : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact attain w17Ok (by decide) (by decide) (by decide)
  · exact attain w23Ok (by decide) (by decide) (by decide)
  · exact attain w31Ok (by decide) (by decide) (by decide)
  · exact attain w39Ok (by decide) (by decide) (by decide)
  · exact attain w49Ok (by decide) (by decide) (by decide)
  · exact attain w59Ok (by decide) (by decide) (by decide)
  · exact attain w71Ok (by decide) (by decide) (by decide)
  · exact attain w83Ok (by decide) (by decide) (by decide)

theorem maximum25 : Maximum 25 93 := attain w93Ok (by decide) (by decide) (by decide)
theorem maximum26 : Maximum 26 98 := attain w98mixedOk (by decide) (by decide) (by decide)

theorem counterexample :
    Maximum 26 98 ∧ ∃ g, Eligible g 98 26 ∧ UniqueSet g 98 26 ∧
      (∀ s, Dominates g 98 s → s.length ≤ 26 →
        s.length = 26 ∧ ¬ PerfectOn g s ∧ ¬ Paired g s) ∧
      (∃ s, Dominates g 98 s ∧ PerfectOn g s ∧ s.length = 28) ∧
      ∀ s, Dominates g 98 s → PerfectOn g s → 28 ≤ s.length :=
  ⟨maximum26,w98mixed,exception.1,exception.2.1,exception.2.2.2,pairedNumber28⟩

#print axioms oddRange
#print axioms maximum25
#print axioms maximum26
#print axioms counterexample
end GirthFourteen
