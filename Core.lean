import Profiles
import Quotient

namespace GirthFourteen

structure Core (r mark : Relation) (rows cols : List Nat) (f : Nat → Nat) : Prop where
  mem : ∀ i < 4, f i ∈ rows
  inj : ∀ i < 4, ∀ j < 4, f i = f j → i = j
  full : ∀ i < 4, ∀ c ∈ cols, r (f i) c = true
  law : ∀ i ∈ rows, ∀ j ∈ rows, ∀ k ∈ cols, ∀ l ∈ cols, i ≠ j → k ≠ l →
    r i k = true → r i l = true → r j k = true → r j l = true →
    changes (mark i k != mark i l) (mark j k != mark j l)
      (mark k i != mark k j) (mark l i != mark l j) = true

def code (mark : Relation) (f : Nat → Nat) (a c : Nat) :=
  pack7 (mark (f 0) c != mark (f 0) a) (mark (f 1) c != mark (f 1) a)
    (mark (f 2) c != mark (f 2) a) (mark (f 3) c != mark (f 3) a)
    (mark c (f 1) != mark c (f 0)) (mark c (f 2) != mark c (f 0))
    (mark c (f 3) != mark c (f 0))

theorem codeFacts (mark : Relation) (f : Nat → Nat) (a c : Nat) :
    code mark f a c < 128 ∧
    ∀ i < 4, bit (code mark f a c) i = (mark (f i) c != mark (f i) a) ∧
      vertical (code mark f a c) i = (mark c (f i) != mark c (f 0)) := by
  obtain ⟨le,u,v,w,x,y,z,t⟩ := digits (mark (f 0) c != mark (f 0) a)
    (mark (f 1) c != mark (f 1) a) (mark (f 2) c != mark (f 2) a)
    (mark (f 3) c != mark (f 3) a) (mark c (f 1) != mark c (f 0))
    (mark c (f 2) != mark c (f 0)) (mark c (f 3) != mark c (f 0))
  refine ⟨le,?_⟩
  intro i hi
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases' with rfl | rfl | rfl | rfl
  · exact ⟨u,by simp [vertical]⟩
  · exact ⟨v,y⟩
  · exact ⟨w,z⟩
  · exact ⟨x,t⟩

theorem cancelBit (a b c : Bool) : ((a != c) != (b != c)) = (a != b) := by
  cases a <;> cases b <;> cases c <;> decide

theorem Core.compatible {r mark : Relation} {rows cols : List Nat} {f : Nat → Nat}
    (h : Core r mark rows cols f) (a : Nat) {k l : Nat} (hk : k ∈ cols) (hl : l ∈ cols)
    (ne : k ≠ l) : fits (code mark f a k) (code mark f a l) = true := by
  have each (i j : Nat) (hi : i < 4) (hj : j < 4) (ij : i ≠ j) :
      testPair (code mark f a k) (code mark f a l) i j = true := by
    have e := h.law _ (h.mem _ hi) _ (h.mem _ hj) _ hk _ hl
      (fun eq => ij (h.inj _ hi _ hj eq)) ne
      (h.full _ hi _ hk) (h.full _ hi _ hl) (h.full _ hj _ hk) (h.full _ hj _ hl)
    have d := (codeFacts mark f a k).2
    have b := (codeFacts mark f a l).2
    rw [testPair,(d _ hi).1,(d _ hj).1,(b _ hi).1,(b _ hj).1,
      (d _ hi).2,(d _ hj).2,(b _ hi).2,(b _ hj).2,cancelBit,cancelBit,cancelBit,cancelBit]
    exact e
  simp only [fits,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨each 0 1 (by decide) (by decide) (by decide),
    each 0 2 (by decide) (by decide) (by decide)⟩,
    each 0 3 (by decide) (by decide) (by decide)⟩,
    each 1 2 (by decide) (by decide) (by decide)⟩,
    each 1 3 (by decide) (by decide) (by decide)⟩,
    each 2 3 (by decide) (by decide) (by decide)⟩

end GirthFourteen
