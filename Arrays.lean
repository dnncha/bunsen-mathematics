import Shapes
import Four

namespace GirthFourteen

def Grid (r x y : Labels) (xs ys : List Nat) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ xs, ∀ k ∈ ys, ∀ l ∈ ys, i ≠ j → k ≠ l →
    r i k = true → r i l = true → r j k = true → r j l = true → Rectangle x y i j k l

def Pattern (m n h : Nat) (x y : Labels) : Prop :=
  ∀ i j k l, i < j → j < m → k < l → l < n →
    (i < h → i ≠ k ∧ i ≠ l) → (j < h → j ≠ k ∧ j ≠ l) → Rectangle x y i j k l

theorem ban {m n h : Nat} {r x y : Labels} {xs ys : List Nat}
    (grid : Grid r x y xs ys) (no : ∀ a b, Pattern m n h a b → False) :
    Forbidden r xs ys m n h := by
  intro as bs hs sa sb da db la lb len inside u v cover
  obtain ⟨f,g,hf,hg,fill⟩ := avoidDiagonal da db inside u v cover
  apply no (fun i j => x (f i) (g j)) (fun i j => y (f i) (g j))
  intro i j k l ij jm kl ln a b
  have i' : i < as.length := by omega
  have j' : j < as.length := by omega
  have k' : k < bs.length := by omega
  have l' : l < bs.length := by omega
  exact grid _ (sa (hf.1 _ i')) _ (sa (hf.1 _ j')) _ (sb (hg.1 _ k')) _ (sb (hg.1 _ l'))
    (fun e => Nat.ne_of_lt ij (hf.2 _ i' _ j' e))
    (fun e => Nat.ne_of_lt kl (hg.2 _ k' _ l' e))
    (fill _ i' _ k' fun t => (a (by omega)).1) (fill _ i' _ l' fun t => (a (by omega)).2)
    (fill _ j' _ k' fun t => (b (by omega)).1) (fill _ j' _ l' fun t => (b (by omega)).2)

theorem completeRule {m n : Nat} {a b : Labels} (h : Pattern m n 0 a b) :
    rectangleRule (fun (i : Fin m) (k : Fin n) => a i.val k.val)
      (fun i k => b i.val k.val) := by
  intro i j k l ij kl
  exact h i.val j.val k.val l.val ij j.isLt kl l.isLt (by omega) (by omega)

theorem exclusions {r x y : Labels} {xs ys : List Nat}
    (grid : Grid r x y xs ys) : Bans r xs ys :=
  ⟨ban grid (fun _ _ h => noK55 _ _ (completeRule h)),
    ban grid (fun _ _ h => noK47 _ _ (completeRule h)),
    ban grid noTwoDisjoint, ban grid noFourDisjoint⟩

theorem transposeGrid {r x y : Labels} {xs ys : List Nat}
    (grid : Grid r x y xs ys) :
    Grid (Flipped r) (Flipped y) (Flipped x) ys xs := by
  intro k hk l hl i hi j hj kl ij ik jk il jl
  have h := grid i hi j hj k hk l hl ij kl ik il jk jl
  unfold Rectangle at h ⊢
  unfold Flipped
  omega

theorem arrayBound {r x y : Labels} {xs ys : List Nat}
    (grid : Grid r x y xs ys)
    (dx : xs.Nodup) (dy : ys.Nodup) (order : xs.length ≤ ys.length)
    (lo : 9 ≤ xs.length+ys.length) (hi : xs.length+ys.length ≤ 12) :
    arcs r xs ys + 16 ≤ 4*(xs.length+ys.length) ∧
    (4*(xs.length+ys.length) ≤ arcs r xs ys + 16 →
      Shape xs.length ys.length (missing r xs ys)) := by
  have h := denseShape (exclusions grid) (exclusions (transposeGrid grid)) dx dy order lo hi
  by_cases dense : 4*(xs.length+ys.length) ≤ arcs r xs ys + 16
  · exact ⟨Nat.le_of_eq (h dense).1,fun _ => (h dense).2⟩
  · exact ⟨by omega, fun e => False.elim (dense e)⟩

#print axioms arrayBound

end GirthFourteen
