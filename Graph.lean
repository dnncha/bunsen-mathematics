import Std

namespace GirthFourteen

abbrev Graph := Nat → List Nat

def Simple (g : Graph) (n : Nat) : Prop :=
  ∀ x < n, (g x).Nodup ∧ ∀ y ∈ g x, y < n ∧ x ≠ y ∧ x ∈ g y

inductive Reach (g : Graph) (x : Nat) : Nat → Prop
  | start : Reach g x x
  | step {y z} : Reach g x y → z ∈ g y → Reach g x z

def Connected (g : Graph) (n : Nat) : Prop :=
  ∀ x < n, ∀ y < n, Reach g x y

def Dominates (g : Graph) (n : Nat) (s : List Nat) : Prop :=
  s.Nodup ∧ s ⊆ List.range n ∧ ∀ x < n, ∃ y ∈ g x, y ∈ s

def Girth (g : Graph) (n : Nat) : Prop :=
  ∀ (p : Nat → Nat) (k : Nat), 3 ≤ k → p 0 < n → p k = p 0 →
    (∀ i < k, p (i+1) ∈ g (p i)) →
    (∀ i j, i < j → j < k → p i ≠ p j) → 14 ≤ k

structure Eligible (g : Graph) (n r : Nat) : Prop where
  simple : Simple g n
  connected : Connected g n
  degree : ∀ x < n, 2 ≤ (g x).length
  girth : Girth g n
  total : ∃ s, Dominates g n s ∧ s.length ≤ r

def walkTest (g : Graph) (root : Nat) : Nat → Nat → Nat → Bool
  | 0, _, x => x != root
  | t+1, prev, x => x != root && (g x).all fun y =>
      y == prev || walkTest g root t x y

theorem walkTest_sound {g : Graph} {root : Nat} {p : Nat → Nat} {k : Nat}
    (hk : 3 ≤ k) (hc : p k = root) (hr : p 0 = root)
    (he : ∀ i < k, p (i+1) ∈ g (p i))
    (hi : ∀ i j, i < j → j < k → p i ≠ p j)
    (t i : Nat) (hit : i+1 ≤ k)
    (ht : walkTest g root t (p i) (p (i+1)) = true) : i+1+t < k := by
  induction t generalizing i with
  | zero =>
    simp [walkTest] at ht
    exact Nat.lt_of_le_of_ne hit fun h => ht (h ▸ hc : p (i+1) = root)
  | succ t ih =>
    rw [walkTest, Bool.and_eq_true, List.all_eq_true] at ht
    have hl : i+1 < k := Nat.lt_of_le_of_ne hit fun h =>
      (bne_iff_ne.mp ht.1) (congrArg p h |>.trans hc)
    have hne : p (i+1+1) ≠ p i := by
      by_cases h : i+1+1 = k
      · rw [h, hc, ← hr]
        exact hi 0 i (by omega) (by omega)
      · exact Ne.symm (hi i _ (by omega : i < i+1+1) (by omega))
    have step := ht.2 _ (he _ hl)
    simp only [hne, beq_iff_eq, Bool.or_eq_true, false_or] at step
    have := ih (i+1) hl step
    omega

def test (g : Graph) (n r : Nat) (d : Nat → Nat) : Bool :=
  decide (r ≤ n) && (List.range n).all fun x =>
    decide (g x).Nodup && decide (2 ≤ (g x).length) &&
    (g x).any (fun y => decide (y < r)) &&
    (x == 0 || (g x).any fun y => decide (d y < d x)) &&
    (g x).all fun y => decide (y < n) && (x != y) && (g y).contains x &&
      walkTest g x 12 x y

theorem certified {g : Graph} {n r : Nat} {d : Nat → Nat}
    (h : test g n r d = true) : Eligible g n r := by
  simp only [test, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, List.contains_iff] at h
  have simple : Simple g n := by
    intro x hx
    refine ⟨(h.2 x hx).1.1.1.1, fun y hy => ?_⟩
    have a := ((h.2 x hx).2 y hy).1
    exact ⟨a.1.1, a.1.2, a.2⟩
  have paths : ∀ z x, x < n → d x = z → Reach g x 0 ∧ Reach g 0 x := by
    intro z
    induction z using Nat.strongRecOn with
    | ind z ih =>
      intro x hx hz
      rcases (h.2 x hx).1.2 with rfl | ⟨y, hy, hd⟩
      · exact ⟨.start, .start⟩
      have a := (simple x hx).2 y hy
      obtain ⟨u,v⟩ := ih (d y) (by omega) y a.1 rfl
      refine ⟨?_, .step v a.2.2⟩
      suffices ∀ w, Reach g y w → Reach g x w from this _ u
      intro w hw
      induction hw with
      | start => exact .step .start hy
      | step _ e ih => exact .step ih e
  refine ⟨simple, ?_, fun x hx => (h.2 x hx).1.1.1.2, ?_, List.range r,
    ⟨List.nodup_range _, ?_, ?_⟩, by simp⟩
  · intro x hx y hy
    have u := (paths _ x hx rfl).1
    have v := (paths _ y hy rfl).2
    clear hy
    induction v with
    | start => exact u
    | step _ e ih => exact .step ih e
  · intro p k hk hp hc he hi
    exact walkTest_sound hk hc rfl he hi 12 0 (by omega) (((h.2 _ hp).2 _ (he 0 (by omega))).2)
  · intro a ha
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp ha) h.1)
  · intro x hx
    simpa only [List.mem_range] using (h.2 x hx).1.1.2

end GirthFourteen
