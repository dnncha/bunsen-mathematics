import Thirteen
import Compression

namespace GirthFourteen
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

def wired (i j : Nat) : Bool :=
  if i < 6 then decide (6 ≤ j ∧ j < 13 ∧ (j < 10 ∨
    (j = 10 ∧ i < 4) ∨ (j = 11 ∧ (i < 2 ∨ 4 ≤ i)) ∨ (j = 12 ∧ 2 ≤ i)))
  else decide (j < 6 ∧ i < 13 ∧ (i < 10 ∨
    (i = 10 ∧ j < 4) ∨ (i = 11 ∧ (j < 2 ∨ 4 ≤ j)) ∨ (i = 12 ∧ 2 ≤ j)))

def ends49 (i j : Nat) : Bool :=
  let v := if i < 6 then i else j
  let u := if i < 6 then j else i
  let p := v % 2 == 1
  let x := u ≥ 8
  let y := u % 2 == 1
  if i < 6 then
    if u < 10 then (if v < 2 then decide x else if v < 4 then y else decide x != y)
    else if u = 10 then p else if u = 11 then p != decide (v < 2) else !p
  else if u < 10 then
    if v < 2 then p else if v < 4 then !((decide x != y) != p) else y != p
  else if u = 10 then decide (2 ≤ v) else decide (4 ≤ v)

def plane := suppress wired ends49 (List.range 13)

theorem bip49 (i j : Nat) (h : wired i j = true) : decide (i < 6) ≠ decide (j < 6) := by
  unfold wired at h
  split at h <;> simp only [decide_eq_true_eq] at h <;>
    simp only [ne_eq,decide_eq_decide] <;> omega

theorem q49 : QuotientData wired (List.range 13) [] := by
  constructor
  · intro i j
    unfold wired
    split <;> split <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq] <;> omega
  · intro i
    cases e : wired i i
    · rfl
    · exact False.elim (bip49 i i e rfl)
  · intro i _ j _ k _ ij ik
    cases e : wired j k
    · rfl
    have := bip49 i j ij
    have := bip49 i k ik
    have := bip49 j k e
    simp only [ne_eq,decide_eq_decide] at *
    omega

theorem law49 : Law wired ends49 (List.range 13) := by
  have check : ∀ i j k l : Fin 13, i ≠ j → k ≠ l →
      wired i k = true → wired i l = true → wired j k = true → wired j l = true →
      changes (ends49 i k != ends49 i l) (ends49 j k != ends49 j l)
        (ends49 k i != ends49 k j) (ends49 l i != ends49 l j) = true := by
    decide +kernel
  intro i hi j hj k hk l hl ij kl
  exact check ⟨i,List.mem_range.mp hi⟩ ⟨j,List.mem_range.mp hj⟩
    ⟨k,List.mem_range.mp hk⟩ ⟨l,List.mem_range.mp hl⟩
    (fun h => ij (congrArg Fin.val h)) (fun h => kl (congrArg Fin.val h))

theorem planeOk : plane.Qualifies := by
  refine ⟨suppressSimple q49 (List.nodup_range _),?_,?_,
    suppressionGirth q49 law49 (fun i => decide (i < 6)) (fun i _ j _ => bip49 i j)⟩
  · have pick : ∀ i : Fin 13, ∀ b : Bool, (List.range 13).any
        (fun j => wired i j && (ends49 i j == b)) = true := by decide +kernel
    intro i hi b
    obtain ⟨j,hj,h⟩ := List.any_eq_true.mp (pick ⟨i,List.mem_range.mp hi⟩ b)
    have e : wired i j = true := (Bool.and_eq_true _ _).mp h |>.1
    have a : ends49 i j = b := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).2
    exact ⟨j,hj,ends49 j i,by simp [plane,suppress,e,a]⟩
  · intro f same
    have step {i j : Nat} (hi : i < 13) (hj : j < 13) (e : wired i j = true) : f i = f j :=
      same i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) (by simp [plane,suppress,e])
    have reach (i : Nat) (hi : i < 13) : f i = f 6 := by
      by_cases h : i < 6
      · exact step hi (by decide) (by simp [wired,h])
      · let j := if i = 12 then 2 else 0
        have hj : j < 6 := by unfold j; split <;> omega
        have e : wired i j = true := by
          simp only [wired,if_neg h,decide_eq_true_eq]
          unfold j
          split <;> omega
        exact (step hi (by omega) e).trans (step (by omega) (by decide) (by simp [wired,hj]))
    intro i hi j hj
    exact (reach i (List.mem_range.mp hi)).trans (reach j (List.mem_range.mp hj)).symm

theorem corollary3 :
    (∃ D : Matched, D.Qualifies ∧ D.pairs.length = 13 ∧ D.edges = 49) ∧
    ∀ D : Matched, D.Qualifies → D.pairs.length = 13 → D.edges ≤ 49 := by
  refine ⟨⟨plane,planeOk,by decide +kernel,by decide +kernel⟩,?_⟩
  intro D h len
  have law : Marked D.edge D.mark D.pairs := by
    intro i hi j hj k hk l hl ij kl ik il jk jl
    have check : ∀ a b c d e f g h : Bool,
        changes (a != b) (c != d) (e != f) (g != h) = true →
        2 ≤ gap a b + gap c d + gap e f + gap g h := by decide +kernel
    exact check _ _ _ _ _ _ _ _ (h.rectangle i hi j hj k hk l hl ij kl ik il jk jl)
  have := allPairs13 h.triangleFree h.unique law len
  unfold Matched.edges
  rw [h.sizeEq,len]
  omega

#print axioms corollary3
end GirthFourteen
