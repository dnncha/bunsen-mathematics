import Placement
import Quotient

namespace GirthFourteen

def missing (r : Relation) : List Nat → List Nat → List Cell
  | [], _ => []
  | x :: xs, ys => ((ys.filter fun y => !r x y).map fun y => (x,y)) ++ missing r xs ys

theorem missing_mem {r : Relation} {xs ys : List Nat} {x y : Nat} :
    (x,y) ∈ missing r xs ys ↔ x ∈ xs ∧ y ∈ ys ∧ r x y = false := by
  induction xs with
  | nil => simp [missing]
  | cons z zs ih =>
    simp [missing,ih]
    constructor
    · rintro (⟨⟨hy,e⟩,rfl⟩ | ⟨hx,hy,e⟩)
      · exact ⟨.inl rfl,hy,e⟩
      · exact ⟨.inr hx,hy,e⟩
    · rintro ⟨rfl | hx,hy,e⟩
      · exact .inl ⟨⟨hy,e⟩,rfl⟩
      · exact .inr ⟨hx,hy,e⟩

theorem missing_count (r : Relation) (xs ys : List Nat) :
    arcs r xs ys + (missing r xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [arcs,missing]
  | cons x xs ih =>
    simp only [arcs,missing,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    have := size_split (r x) ys
    omega

def Shape (a b : Nat) (hs : List Cell) : Prop :=
  (a = 4 ∧ (b = 5 ∨ b = 6) ∧ hs = []) ∨
  (a = 5 ∧ b = 5 ∧ hs.length = 1) ∨
  (a = 5 ∧ b = 6 ∧ ∃ x y z, y ≠ z ∧ hs = [(x,y),(x,z)]) ∨
  (a = 6 ∧ b = 6 ∧ (PairedRows hs ∨ PairedRows (hs.map Prod.swap)))

theorem dimensions : ∀ a b : Fin 13,
    a.val ≤ b.val → 9 ≤ a.val+b.val → a.val+b.val ≤ 12 →
    4*(a.val+b.val) ≤ a.val*b.val+16 →
    (a.val = 4 ∧ 5 ≤ b.val) ∨ (a.val = 5 ∧ 5 ≤ b.val) ∨
    (a.val = 6 ∧ b.val = 6) := by decide +kernel

structure Bans (r : Relation) (xs ys : List Nat) : Prop where
  square : Forbidden r xs ys 5 5 0
  wide : Forbidden r xs ys 4 7 0
  two : Forbidden r xs ys 5 6 2
  four : Forbidden r xs ys 6 6 4

theorem denseShape {r : Relation} {xs ys : List Nat}
    (bans : Bans r xs ys) (trans : Bans (Flipped r) ys xs)
    (dx : xs.Nodup) (dy : ys.Nodup) (order : xs.length ≤ ys.length)
    (lo : 9 ≤ xs.length+ys.length) (hi : xs.length+ys.length ≤ 12)
    (dense : 4*(xs.length+ys.length) ≤ arcs r xs ys + 16) :
    arcs r xs ys + 16 = 4*(xs.length+ys.length) ∧
      Shape xs.length ys.length (missing r xs ys) := by
  let hs := missing r xs ys
  have inside : Inside xs ys hs := by
    rintro ⟨x,y⟩ ht
    have mem := missing_mem.mp ht
    exact ⟨mem.1,mem.2.1⟩
  have cover : Covers r xs ys hs := fun _ hx _ hy e => missing_mem.mpr ⟨hx,hy,e⟩
  have count : arcs r xs ys + hs.length = xs.length * ys.length := missing_count _ _ _
  have dim := dimensions ⟨xs.length,by omega⟩ ⟨ys.length,by omega⟩ order lo hi (by simp; omega)
  simp only at dim
  have selfX := List.Subset.refl xs
  have selfY := List.Subset.refl ys
  change _ ∧ Shape _ _ hs
  rcases dim with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · rw [a] at count
    have len : hs.length = 0 := by omega
    have nil : hs = [] := by simpa using len
    by_cases wide : 7 ≤ ys.length
    · exact False.elim (bans.wide xs ys hs selfX selfY dx dy (by omega)
        wide (Nat.le_of_eq len) inside (by simp [nil]) (by simp [nil]) cover)
    exact ⟨by omega,.inl ⟨a,by omega,nil⟩⟩
  · rw [a] at count
    by_cases five : ys.length = 5
    · have hpos : hs.length ≠ 0 := by
        intro hz
        have nil : hs = [] := by simpa using hz
        exact bans.square xs ys hs selfX selfY dx dy (by omega) b (Nat.le_of_eq hz)
          inside (by simp [nil]) (by simp [nil]) cover
      exact ⟨by omega,.inr (.inl ⟨a,five,by omega⟩)⟩
    by_cases six : ys.length = 6
    · obtain ⟨x,y,z,eq,ne,_⟩ := fiveSix bans.square bans.two xs ys hs selfX selfY
        dx dy (by omega) (by omega) cover (by omega)
      have len : hs.length = 2 := by simp [eq]
      exact ⟨by omega,.inr (.inr (.inl ⟨a,six,x,y,z,ne,eq⟩))⟩
    exact False.elim (fiveSeven bans.square bans.two bans.wide dx dy
      (by omega) (by omega) cover (by omega))
  · rw [a,b] at count
    obtain ⟨len,shape⟩ := sixSix bans.square bans.two trans.square trans.two bans.four
      dx dy (by omega) (by omega) inside cover (by omega)
    exact ⟨by omega,.inr (.inr (.inr ⟨a,b,shape⟩))⟩

end GirthFourteen
