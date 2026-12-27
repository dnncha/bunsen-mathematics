import Sharp
import Count
import Examples

namespace GirthFourteen

theorem Packing.labels {g n s c p b} (F : Packing g n s c p b) :
    Marked F.edge F.mark p := by
  intro i hi j hj k hk l hl
  exact F.switches hi hj hk hl

theorem quadratic {g : Graph} {n m : Nat} (h : Eligible g n (2*m)) :
    n ≤ 2*m + 2*(m*m/4) ∧ (10 ≤ m → n < 2*m + 2*(m*m/4)) := by
  obtain ⟨s,dom,budget⟩ := h.total
  obtain ⟨c,p,b,⟨F⟩⟩ := pack h dom
  have cap := F.sets.size
  have sz : 2*(p.length+b.length)+b.length ≤ 2*m := by omega
  have order := F.order
  obtain ⟨e,he⟩ := twiceArcs F.edge_sym F.irreflexive (p++b)
  rw [← doubled F.quotient] at he
  have ub := linkBound F.quotient sz he
  refine ⟨by omega,?_⟩
  intro hm
  have strict := strictLinks F.quotient sz he
    (F.sets.unique.sublist (List.sublist_append_left p b)) F.labels hm
  omega

theorem Packing.sharp {g n s c p b m} (F : Packing g n s c p b)
    (budget : s.length ≤ 2*m) (lo : 9 ≤ m) (hi : m ≤ 12) :
    n + 32 ≤ 10*m ∧ (10*m ≤ n+32 →
      s.length = 2*m ∧ b = [] ∧ p.length = m ∧ ExtremalCut F.edge p ∧
        (List.range n).Perm (s ++ F.ends (p++b) (p++b))) := by
  have sz := Nat.le_trans F.sets.size budget
  have hp := F.sets.unique.sublist (List.sublist_append_left p b)
  obtain ⟨upper,rigid⟩ := sharpQuotient F.quotient sz hp F.colors F.labels lo hi
  have order := F.order
  refine ⟨by omega,?_⟩
  intro eq
  obtain ⟨nil,len,cut⟩ := rigid (by omega)
  exact ⟨by omega,nil,len,cut,F.exactCover (by omega)⟩

theorem sharpOrder {g : Graph} {n m : Nat} (h : Eligible g n (2*m))
    (lo : 9 ≤ m) (hi : m ≤ 12) : n + 32 ≤ 10*m := by
  obtain ⟨s,dom,budget⟩ := h.total
  obtain ⟨c,p,b,⟨F⟩⟩ := pack h dom
  exact (F.sharp budget lo hi).1

def Maximum (r n : Nat) :=
  (∃ g, Eligible g n r) ∧ ∀ k g, Eligible g k r → k ≤ n

theorem ceilingIff (m : Nat) (lo : 4 ≤ m) :
    Maximum (2*m) (2*m + 2*(m*m/4)) ↔ m ≤ 9 := by
  constructor
  · rintro ⟨⟨g,h⟩,_⟩
    have := (quadratic h).2
    omega
  · intro hi
    refine ⟨?_,fun _ _ h => (quadratic h).1⟩
    have cases' : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,g16_eligible⟩
    · exact ⟨_,g22_eligible⟩
    · exact ⟨_,g30_eligible⟩
    · exact ⟨_,g38_eligible⟩
    · exact ⟨_,g48_eligible⟩
    · exact ⟨_,g58_eligible⟩

theorem maximum18 : Maximum 18 58 :=
  (ceilingIff 9 (by decide)).mpr (by decide)

theorem maximum20 : Maximum 20 68 := by
  refine ⟨⟨_,g68A_eligible⟩,?_⟩
  intro n g h
  have := sharpOrder (m := 10) h (by decide) (by decide)
  omega

theorem maximum22 : Maximum 22 78 := by
  refine ⟨⟨_,g78_eligible⟩,?_⟩
  intro n g h
  have := sharpOrder (m := 11) h (by decide) (by decide)
  omega

theorem maximum24 : Maximum 24 88 := by
  refine ⟨⟨_,g88same_eligible⟩,?_⟩
  intro n g h
  have := sharpOrder (m := 12) h (by decide) (by decide)
  omega

#print axioms quadratic
#print axioms sharpOrder
#print axioms ceilingIff
#print axioms maximum18
#print axioms maximum20
#print axioms maximum22
#print axioms maximum24
#print axioms Packing.sharp

end GirthFourteen
