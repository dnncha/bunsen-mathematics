import Bounds

namespace GirthFourteen

set_option maxHeartbeats 16000000

abbrev Labels := Nat → Nat → Bool

def Rectangle (x y : Labels) (i j k l : Nat) : Prop :=
  2 ≤ gap (x i k) (x i l) + gap (x j k) (x j l) +
    gap (y i k) (y j k) + gap (y i l) (y j l)

def DiagonalRule (rows holes : Nat) (x y : Labels) : Prop :=
  ∀ i j k l, i < j → j < rows → k < l → l < 6 →
    (i < holes → i ≠ k ∧ i ≠ l) → (j < holes → j ≠ k ∧ j ≠ l) →
    Rectangle x y i j k l

theorem three {x y : Labels} {i j a b c : Nat}
    (hab : Rectangle x y i j a b)
    (hac : Rectangle x y i j a c)
    (hbc : Rectangle x y i j b c) :
    1 ≤ gap (y i a) (y j a) + gap (y i b) (y j b) + gap (y i c) (y j c) := by
  have p := perimeter (x i a) (x i b) (x i c)
  have q := perimeter (x j a) (x j b) (x j c)
  unfold Rectangle at *
  omega

theorem spread (a b c d : Bool) :
    gap a b + gap a c + gap a d + gap b c + gap b d + gap c d = 4 →
      1 ≤ gap b c + gap b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem unitGap (a b : Bool) : gap a b ≤ 1 := by
  cases a <;> cases b <;> decide

theorem d5_01 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    2 ≤ gap (y 0 2) (y 1 2) + gap (y 0 3) (y 1 3) + gap (y 0 4) (y 1 4) + gap (y 0 5) (y 1 5) := by
  have r23 := h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  exact t2345

theorem d5_02 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    3 ≤ gap (y 0 1) (y 2 1) + gap (y 0 2) (y 2 2) + gap (y 0 3) (y 2 3) + gap (y 0 4) (y 2 4) + gap (y 0 5) (y 2 5) := by
  have r12 := h 0 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r13 := h 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r14 := h 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r15 := h 0 2 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r23 := h 0 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 0 2 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 0 2 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t123 := three r12 r13 r23
  have t124 := three r12 r14 r24
  have t125 := three r12 r15 r25
  have t134 := three r13 r14 r34
  have t135 := three r13 r15 r35
  have t145 := three r14 r15 r45
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t1234 := support4 _ _ _ _ t234 t134 t124 t123
  have t1235 := support4 _ _ _ _ t235 t135 t125 t123
  have t1245 := support4 _ _ _ _ t245 t145 t125 t124
  have t1345 := support4 _ _ _ _ t345 t145 t135 t134
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  have t12345 := support5 _ _ _ _ _ t2345 t1345 t1245 t1235 t1234
  exact t12345

theorem d5_03 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    3 ≤ gap (y 0 1) (y 3 1) + gap (y 0 2) (y 3 2) + gap (y 0 3) (y 3 3) + gap (y 0 4) (y 3 4) + gap (y 0 5) (y 3 5) := by
  have r12 := h 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r13 := h 0 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r14 := h 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r15 := h 0 3 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r23 := h 0 3 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 0 3 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 0 3 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 0 3 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t123 := three r12 r13 r23
  have t124 := three r12 r14 r24
  have t125 := three r12 r15 r25
  have t134 := three r13 r14 r34
  have t135 := three r13 r15 r35
  have t145 := three r14 r15 r45
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t1234 := support4 _ _ _ _ t234 t134 t124 t123
  have t1235 := support4 _ _ _ _ t235 t135 t125 t123
  have t1245 := support4 _ _ _ _ t245 t145 t125 t124
  have t1345 := support4 _ _ _ _ t345 t145 t135 t134
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  have t12345 := support5 _ _ _ _ _ t2345 t1345 t1245 t1235 t1234
  exact t12345

theorem d5_04 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    3 ≤ gap (y 0 1) (y 4 1) + gap (y 0 2) (y 4 2) + gap (y 0 3) (y 4 3) + gap (y 0 4) (y 4 4) + gap (y 0 5) (y 4 5) := by
  have r12 := h 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r13 := h 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r14 := h 0 4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r15 := h 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r23 := h 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 0 4 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 0 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 0 4 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 0 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 0 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t123 := three r12 r13 r23
  have t124 := three r12 r14 r24
  have t125 := three r12 r15 r25
  have t134 := three r13 r14 r34
  have t135 := three r13 r15 r35
  have t145 := three r14 r15 r45
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t1234 := support4 _ _ _ _ t234 t134 t124 t123
  have t1235 := support4 _ _ _ _ t235 t135 t125 t123
  have t1245 := support4 _ _ _ _ t245 t145 t125 t124
  have t1345 := support4 _ _ _ _ t345 t145 t135 t134
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  have t12345 := support5 _ _ _ _ _ t2345 t1345 t1245 t1235 t1234
  exact t12345

theorem d5_12 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    3 ≤ gap (y 1 0) (y 2 0) + gap (y 1 2) (y 2 2) + gap (y 1 3) (y 2 3) + gap (y 1 4) (y 2 4) + gap (y 1 5) (y 2 5) := by
  have r02 := h 1 2 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r03 := h 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r04 := h 1 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r05 := h 1 2 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r23 := h 1 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 1 2 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 1 2 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t023 := three r02 r03 r23
  have t024 := three r02 r04 r24
  have t025 := three r02 r05 r25
  have t034 := three r03 r04 r34
  have t035 := three r03 r05 r35
  have t045 := three r04 r05 r45
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t0234 := support4 _ _ _ _ t234 t034 t024 t023
  have t0235 := support4 _ _ _ _ t235 t035 t025 t023
  have t0245 := support4 _ _ _ _ t245 t045 t025 t024
  have t0345 := support4 _ _ _ _ t345 t045 t035 t034
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  have t02345 := support5 _ _ _ _ _ t2345 t0345 t0245 t0235 t0234
  exact t02345

theorem d5_13 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    3 ≤ gap (y 1 0) (y 3 0) + gap (y 1 2) (y 3 2) + gap (y 1 3) (y 3 3) + gap (y 1 4) (y 3 4) + gap (y 1 5) (y 3 5) := by
  have r02 := h 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r03 := h 1 3 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r04 := h 1 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r05 := h 1 3 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r23 := h 1 3 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 1 3 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 1 3 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 1 3 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t023 := three r02 r03 r23
  have t024 := three r02 r04 r24
  have t025 := three r02 r05 r25
  have t034 := three r03 r04 r34
  have t035 := three r03 r05 r35
  have t045 := three r04 r05 r45
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t0234 := support4 _ _ _ _ t234 t034 t024 t023
  have t0235 := support4 _ _ _ _ t235 t035 t025 t023
  have t0245 := support4 _ _ _ _ t245 t045 t025 t024
  have t0345 := support4 _ _ _ _ t345 t045 t035 t034
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  have t02345 := support5 _ _ _ _ _ t2345 t0345 t0245 t0235 t0234
  exact t02345

theorem d5_14 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    3 ≤ gap (y 1 0) (y 4 0) + gap (y 1 2) (y 4 2) + gap (y 1 3) (y 4 3) + gap (y 1 4) (y 4 4) + gap (y 1 5) (y 4 5) := by
  have r02 := h 1 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r03 := h 1 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r04 := h 1 4 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r05 := h 1 4 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r23 := h 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 1 4 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 1 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 1 4 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 1 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 1 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t023 := three r02 r03 r23
  have t024 := three r02 r04 r24
  have t025 := three r02 r05 r25
  have t034 := three r03 r04 r34
  have t035 := three r03 r05 r35
  have t045 := three r04 r05 r45
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t0234 := support4 _ _ _ _ t234 t034 t024 t023
  have t0235 := support4 _ _ _ _ t235 t035 t025 t023
  have t0245 := support4 _ _ _ _ t245 t045 t025 t024
  have t0345 := support4 _ _ _ _ t345 t045 t035 t034
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  have t02345 := support5 _ _ _ _ _ t2345 t0345 t0245 t0235 t0234
  exact t02345

theorem d5_23 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    4 ≤ gap (y 2 0) (y 3 0) + gap (y 2 1) (y 3 1) + gap (y 2 2) (y 3 2) + gap (y 2 3) (y 3 3) + gap (y 2 4) (y 3 4) + gap (y 2 5) (y 3 5) := by
  have r01 := h 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r02 := h 2 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r03 := h 2 3 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r04 := h 2 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r05 := h 2 3 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r12 := h 2 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r13 := h 2 3 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r14 := h 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r15 := h 2 3 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r23 := h 2 3 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 2 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 2 3 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 2 3 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 2 3 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t012 := three r01 r02 r12
  have t013 := three r01 r03 r13
  have t014 := three r01 r04 r14
  have t015 := three r01 r05 r15
  have t023 := three r02 r03 r23
  have t024 := three r02 r04 r24
  have t025 := three r02 r05 r25
  have t034 := three r03 r04 r34
  have t035 := three r03 r05 r35
  have t045 := three r04 r05 r45
  have t123 := three r12 r13 r23
  have t124 := three r12 r14 r24
  have t125 := three r12 r15 r25
  have t134 := three r13 r14 r34
  have t135 := three r13 r15 r35
  have t145 := three r14 r15 r45
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t0123 := support4 _ _ _ _ t123 t023 t013 t012
  have t0124 := support4 _ _ _ _ t124 t024 t014 t012
  have t0125 := support4 _ _ _ _ t125 t025 t015 t012
  have t0134 := support4 _ _ _ _ t134 t034 t014 t013
  have t0135 := support4 _ _ _ _ t135 t035 t015 t013
  have t0145 := support4 _ _ _ _ t145 t045 t015 t014
  have t0234 := support4 _ _ _ _ t234 t034 t024 t023
  have t0235 := support4 _ _ _ _ t235 t035 t025 t023
  have t0245 := support4 _ _ _ _ t245 t045 t025 t024
  have t0345 := support4 _ _ _ _ t345 t045 t035 t034
  have t1234 := support4 _ _ _ _ t234 t134 t124 t123
  have t1235 := support4 _ _ _ _ t235 t135 t125 t123
  have t1245 := support4 _ _ _ _ t245 t145 t125 t124
  have t1345 := support4 _ _ _ _ t345 t145 t135 t134
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  have t01234 := support5 _ _ _ _ _ t1234 t0234 t0134 t0124 t0123
  have t01235 := support5 _ _ _ _ _ t1235 t0235 t0135 t0125 t0123
  have t01245 := support5 _ _ _ _ _ t1245 t0245 t0145 t0125 t0124
  have t01345 := support5 _ _ _ _ _ t1345 t0345 t0145 t0135 t0134
  have t02345 := support5 _ _ _ _ _ t2345 t0345 t0245 t0235 t0234
  have t12345 := support5 _ _ _ _ _ t2345 t1345 t1245 t1235 t1234
  have t012345 := support6 _ _ _ _ _ _ t12345 t02345 t01345 t01245 t01235 t01234
  exact t012345

theorem d5_24 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    4 ≤ gap (y 2 0) (y 4 0) + gap (y 2 1) (y 4 1) + gap (y 2 2) (y 4 2) + gap (y 2 3) (y 4 3) + gap (y 2 4) (y 4 4) + gap (y 2 5) (y 4 5) := by
  have r01 := h 2 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r02 := h 2 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r03 := h 2 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r04 := h 2 4 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r05 := h 2 4 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r12 := h 2 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r13 := h 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r14 := h 2 4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r15 := h 2 4 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r23 := h 2 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 2 4 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 2 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 2 4 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 2 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 2 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t012 := three r01 r02 r12
  have t013 := three r01 r03 r13
  have t014 := three r01 r04 r14
  have t015 := three r01 r05 r15
  have t023 := three r02 r03 r23
  have t024 := three r02 r04 r24
  have t025 := three r02 r05 r25
  have t034 := three r03 r04 r34
  have t035 := three r03 r05 r35
  have t045 := three r04 r05 r45
  have t123 := three r12 r13 r23
  have t124 := three r12 r14 r24
  have t125 := three r12 r15 r25
  have t134 := three r13 r14 r34
  have t135 := three r13 r15 r35
  have t145 := three r14 r15 r45
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t0123 := support4 _ _ _ _ t123 t023 t013 t012
  have t0124 := support4 _ _ _ _ t124 t024 t014 t012
  have t0125 := support4 _ _ _ _ t125 t025 t015 t012
  have t0134 := support4 _ _ _ _ t134 t034 t014 t013
  have t0135 := support4 _ _ _ _ t135 t035 t015 t013
  have t0145 := support4 _ _ _ _ t145 t045 t015 t014
  have t0234 := support4 _ _ _ _ t234 t034 t024 t023
  have t0235 := support4 _ _ _ _ t235 t035 t025 t023
  have t0245 := support4 _ _ _ _ t245 t045 t025 t024
  have t0345 := support4 _ _ _ _ t345 t045 t035 t034
  have t1234 := support4 _ _ _ _ t234 t134 t124 t123
  have t1235 := support4 _ _ _ _ t235 t135 t125 t123
  have t1245 := support4 _ _ _ _ t245 t145 t125 t124
  have t1345 := support4 _ _ _ _ t345 t145 t135 t134
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  have t01234 := support5 _ _ _ _ _ t1234 t0234 t0134 t0124 t0123
  have t01235 := support5 _ _ _ _ _ t1235 t0235 t0135 t0125 t0123
  have t01245 := support5 _ _ _ _ _ t1245 t0245 t0145 t0125 t0124
  have t01345 := support5 _ _ _ _ _ t1345 t0345 t0145 t0135 t0134
  have t02345 := support5 _ _ _ _ _ t2345 t0345 t0245 t0235 t0234
  have t12345 := support5 _ _ _ _ _ t2345 t1345 t1245 t1235 t1234
  have t012345 := support6 _ _ _ _ _ _ t12345 t02345 t01345 t01245 t01235 t01234
  exact t012345

theorem d5_34 {x y : Labels} (h : DiagonalRule 5 2 x y) :
    4 ≤ gap (y 3 0) (y 4 0) + gap (y 3 1) (y 4 1) + gap (y 3 2) (y 4 2) + gap (y 3 3) (y 4 3) + gap (y 3 4) (y 4 4) + gap (y 3 5) (y 4 5) := by
  have r01 := h 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r02 := h 3 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r03 := h 3 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r04 := h 3 4 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r05 := h 3 4 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r12 := h 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r13 := h 3 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r14 := h 3 4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r15 := h 3 4 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r23 := h 3 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r24 := h 3 4 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r25 := h 3 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r34 := h 3 4 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r35 := h 3 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r45 := h 3 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t012 := three r01 r02 r12
  have t013 := three r01 r03 r13
  have t014 := three r01 r04 r14
  have t015 := three r01 r05 r15
  have t023 := three r02 r03 r23
  have t024 := three r02 r04 r24
  have t025 := three r02 r05 r25
  have t034 := three r03 r04 r34
  have t035 := three r03 r05 r35
  have t045 := three r04 r05 r45
  have t123 := three r12 r13 r23
  have t124 := three r12 r14 r24
  have t125 := three r12 r15 r25
  have t134 := three r13 r14 r34
  have t135 := three r13 r15 r35
  have t145 := three r14 r15 r45
  have t234 := three r23 r24 r34
  have t235 := three r23 r25 r35
  have t245 := three r24 r25 r45
  have t345 := three r34 r35 r45
  have t0123 := support4 _ _ _ _ t123 t023 t013 t012
  have t0124 := support4 _ _ _ _ t124 t024 t014 t012
  have t0125 := support4 _ _ _ _ t125 t025 t015 t012
  have t0134 := support4 _ _ _ _ t134 t034 t014 t013
  have t0135 := support4 _ _ _ _ t135 t035 t015 t013
  have t0145 := support4 _ _ _ _ t145 t045 t015 t014
  have t0234 := support4 _ _ _ _ t234 t034 t024 t023
  have t0235 := support4 _ _ _ _ t235 t035 t025 t023
  have t0245 := support4 _ _ _ _ t245 t045 t025 t024
  have t0345 := support4 _ _ _ _ t345 t045 t035 t034
  have t1234 := support4 _ _ _ _ t234 t134 t124 t123
  have t1235 := support4 _ _ _ _ t235 t135 t125 t123
  have t1245 := support4 _ _ _ _ t245 t145 t125 t124
  have t1345 := support4 _ _ _ _ t345 t145 t135 t134
  have t2345 := support4 _ _ _ _ t345 t245 t235 t234
  have t01234 := support5 _ _ _ _ _ t1234 t0234 t0134 t0124 t0123
  have t01235 := support5 _ _ _ _ _ t1235 t0235 t0135 t0125 t0123
  have t01245 := support5 _ _ _ _ _ t1245 t0245 t0145 t0125 t0124
  have t01345 := support5 _ _ _ _ _ t1345 t0345 t0145 t0135 t0134
  have t02345 := support5 _ _ _ _ _ t2345 t0345 t0245 t0235 t0234
  have t12345 := support5 _ _ _ _ _ t2345 t1345 t1245 t1235 t1234
  have t012345 := support6 _ _ _ _ _ _ t12345 t02345 t01345 t01245 t01235 t01234
  exact t012345


theorem triangleParity (a b c d t : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 4 ≤ d + c)
    (hd : d ≤ 1) (eq : a+b+c = 2*t) : 10 + d ≤ a + b + (d+c) := by
  omega

theorem tripleFive (a b c : Nat → Bool)
    (ha : 3 ≤ gap (a 1) (b 1) + gap (a 2) (b 2) + gap (a 3) (b 3) + gap (a 4) (b 4) + gap (a 5) (b 5))
    (hb : 3 ≤ gap (a 1) (c 1) + gap (a 2) (c 2) + gap (a 3) (c 3) + gap (a 4) (c 4) + gap (a 5) (c 5))
    (hc : 4 ≤ gap (b 0) (c 0) + gap (b 1) (c 1) + gap (b 2) (c 2) + gap (b 3) (c 3) + gap (b 4) (c 4) + gap (b 5) (c 5)) :
    10 + gap (b 0) (c 0) ≤
      (gap (a 1) (b 1) + gap (a 2) (b 2) + gap (a 3) (b 3) + gap (a 4) (b 4) + gap (a 5) (b 5)) +
      (gap (a 1) (c 1) + gap (a 2) (c 2) + gap (a 3) (c 3) + gap (a 4) (c 4) + gap (a 5) (c 5)) +
      (gap (b 0) (c 0) + gap (b 1) (c 1) + gap (b 2) (c 2) + gap (b 3) (c 3) + gap (b 4) (c 4) + gap (b 5) (c 5)) := by
  simp only [Nat.add_assoc] at hc
  refine Nat.le_trans (triangleParity _ _ _ _ (((gap (a 1) (b 1) + gap (a 1) (c 1) + gap (b 1) (c 1)) / 2) +
    ((gap (a 2) (b 2) + gap (a 2) (c 2) + gap (b 2) (c 2)) / 2) +
    ((gap (a 3) (b 3) + gap (a 3) (c 3) + gap (b 3) (c 3)) / 2) +
    ((gap (a 4) (b 4) + gap (a 4) (c 4) + gap (b 4) (c 4)) / 2) +
    ((gap (a 5) (b 5) + gap (a 5) (c 5) + gap (b 5) (c 5)) / 2)) ha hb hc (unitGap _ _) ?_) ?_
  case refine_2 =>
    exact Nat.le_of_eq (by ac_rfl)
  simp only [Nat.mul_add]
  rw [← parity (a 1) (b 1) (c 1)]
  rw [← parity (a 2) (b 2) (c 2)]
  rw [← parity (a 3) (b 3) (c 3)]
  rw [← parity (a 4) (b 4) (c 4)]
  rw [← parity (a 5) (b 5) (c 5)]
  ac_rfl

theorem squeeze (x y a b c : Nat)
    (low : (10 + x + (10 + y)) + 44 ≤ a)
    (high : b ≤ 60) (same : a = b + c) (cap : c ≤ 4) :
    c = 4 ∧ x + y ≤ 0 := by omega

theorem noTwoDisjoint (x y : Labels) (h : DiagonalRule 5 2 x y) : False := by
  have d01 := d5_01 h
  have d02 := d5_02 h
  have d03 := d5_03 h
  have d04 := d5_04 h
  have d12 := d5_12 h
  have d13 := d5_13 h
  have d14 := d5_14 h
  have d23 := d5_23 h
  have d24 := d5_24 h
  have d34 := d5_34 h
  have c0 := capacity4 (y 1 0) (y 2 0) (y 3 0) (y 4 0)
  have c1 := capacity4 (y 0 1) (y 2 1) (y 3 1) (y 4 1)
  have c2 := capacity5 (y 0 2) (y 1 2) (y 2 2) (y 3 2) (y 4 2)
  have c3 := capacity5 (y 0 3) (y 1 3) (y 2 3) (y 3 3) (y 4 3)
  have c4 := capacity5 (y 0 4) (y 1 4) (y 2 4) (y 3 4) (y 4 4)
  have c5 := capacity5 (y 0 5) (y 1 5) (y 2 5) (y 3 5) (y 4 5)
  have p := tripleFive (y 0) (y 2) (y 3) d02 d03 d23
  have q := tripleFive (y 0) (y 2) (y 4) d02 d04 d24
  have low := Nat.add_le_add (Nat.add_le_add p q) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add d01 (Nat.add_le_add d12 d13)) (Nat.add_le_add (Nat.add_le_add d14 d34) (Nat.add_le_add d01 d03))) (Nat.add_le_add (Nat.add_le_add d04 (Nat.add_le_add d12 d13)) (Nat.add_le_add (Nat.add_le_add d14 d23) (Nat.add_le_add d24 d34))))
  have high := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c1 c2) (Nat.add_le_add c3 (Nat.add_le_add c4 c5))) (Nat.add_le_add (Nat.add_le_add c0 (Nat.add_le_add c1 c2)) (Nat.add_le_add c3 (Nat.add_le_add c4 c5))))
  have result := squeeze (gap (y 2 0) (y 3 0)) (gap (y 2 0) (y 4 0)) _ _ _ low high (by ac_rfl) c0
  have s := spread (y 1 0) (y 2 0) (y 3 0) (y 4 0) result.1
  exact Nat.not_lt_of_ge result.2 s

#print axioms noTwoDisjoint

end GirthFourteen
