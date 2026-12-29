import Star
import Thirteen
import Mixed
namespace GirthFourteen

theorem Packing.capLinks {n z : Nat} {g : Graph} {s p b : List Nat} {c : Nat → Nat}
    (F : Packing g n s c p b) (budget : s.length ≤ z) (hi : z ≤ 26)
    (odd : z%2 = 1 ∨ z = 26) : twiceLinks F.edge p b ≤ 2*budgetOrder z := by
  have law : Marked F.edge F.mark p := by
    intro i hi j hj k hk l hl
    exact F.switches hi hj hk hl
  have nd := F.sets.unique.sublist (List.sublist_append_left p b)
  have size := F.sets.size
  obtain ⟨e,he⟩ := twiceArcs F.edge_sym F.irreflexive (p++b)
  rw [← doubled F.quotient] at he
  apply Classical.byContradiction
  intro no
  rcases mixedCases F.quotient nd law F.colors (Nat.le_trans size budget) hi odd
    (by omega) with ⟨rfl,len⟩ | ⟨hb,hp,_,a,d,perm,la,ld,dense,cross,both⟩
  · have := allPairs13 F.quotient nd law len
    simp only [twiceLinks,arcs,Nat.mul_zero,Nat.add_zero] at no
    rw [show z = 26 by omega] at no
    simp only [budgetOrder, show ¬ (26 : Nat) ≤ 23 by decide, show (26 : Nat) ≠ 25 by decide, if_false] at no
    omega
  · exact F.noTwoStars (by omega) hb hp perm la ld dense cross both

theorem upperBound {n z : Nat} {g : Graph} (ok : Eligible g n z)
    (hi : z ≤ 26) (odd : z%2 = 1 ∨ z = 26) : n ≤ z + 2*budgetOrder z := by
  obtain ⟨s,dom,budget⟩ := ok.total
  obtain ⟨c,p,b,⟨F⟩⟩ := pack ok dom
  have := F.capLinks budget hi odd
  have := F.order
  omega

#print axioms upperBound
end GirthFourteen
