import Std

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

namespace GirthFourteen

def gap (a b : Bool) : Nat := if a = b then 0 else 1

def rectangleRule {m n : Nat} (x y : Fin m → Fin n → Bool) : Prop :=
  ∀ i j k l, i < j → k < l →
    2 ≤ gap (x i k) (x i l) + gap (x j k) (x j l) +
        gap (y i k) (y j k) + gap (y i l) (y j l)

theorem perimeter (a b c : Bool) :
    gap a b + gap a c + gap b c ≤ 2 := by
  cases a <;> cases b <;> cases c <;> decide

theorem parity (a b c : Bool) :
    gap a b + gap a c + gap b c = 2 * ((gap a b + gap a c + gap b c) / 2) := by
  cases a <;> cases b <;> cases c <;> decide

theorem agreement {m n : Nat} {x y : Fin m → Fin n → Bool}
    (h : rectangleRule x y) (i j : Fin m) (a b c : Fin n)
    (ij : i < j) (ab : a < b) (bc : b < c) :
    1 ≤ gap (y i a) (y j a) + gap (y i b) (y j b) + gap (y i c) (y j c) := by
  have p := perimeter (x i a) (x i b) (x i c)
  have q := perimeter (x j a) (x j b) (x j c)
  have r := h i j a b ij ab
  have s := h i j b c ij bc
  have t := h i j a c ij (by omega)
  omega

theorem support4 (d0 d1 d2 d3 : Nat)
    (h0 : 1 ≤ d1 + d2 + d3)
    (h1 : 1 ≤ d0 + d2 + d3)
    (h2 : 1 ≤ d0 + d1 + d3)
    (h3 : 1 ≤ d0 + d1 + d2)
    : 2 ≤ d0 + d1 + d2 + d3 := by
  omega

theorem support5 (d0 d1 d2 d3 d4 : Nat)
    (h0 : 2 ≤ d1 + d2 + d3 + d4)
    (h1 : 2 ≤ d0 + d2 + d3 + d4)
    (h2 : 2 ≤ d0 + d1 + d3 + d4)
    (h3 : 2 ≤ d0 + d1 + d2 + d4)
    (h4 : 2 ≤ d0 + d1 + d2 + d3)
    : 3 ≤ d0 + d1 + d2 + d3 + d4 := by
  omega

theorem support6 (d0 d1 d2 d3 d4 d5 : Nat)
    (h0 : 3 ≤ d1 + d2 + d3 + d4 + d5)
    (h1 : 3 ≤ d0 + d2 + d3 + d4 + d5)
    (h2 : 3 ≤ d0 + d1 + d3 + d4 + d5)
    (h3 : 3 ≤ d0 + d1 + d2 + d4 + d5)
    (h4 : 3 ≤ d0 + d1 + d2 + d3 + d5)
    (h5 : 3 ≤ d0 + d1 + d2 + d3 + d4)
    : 4 ≤ d0 + d1 + d2 + d3 + d4 + d5 := by
  omega

theorem support7 (d0 d1 d2 d3 d4 d5 d6 : Nat)
    (h0 : 4 ≤ d1 + d2 + d3 + d4 + d5 + d6)
    (h1 : 4 ≤ d0 + d2 + d3 + d4 + d5 + d6)
    (h2 : 4 ≤ d0 + d1 + d3 + d4 + d5 + d6)
    (h3 : 4 ≤ d0 + d1 + d2 + d4 + d5 + d6)
    (h4 : 4 ≤ d0 + d1 + d2 + d3 + d5 + d6)
    (h5 : 4 ≤ d0 + d1 + d2 + d3 + d4 + d6)
    (h6 : 4 ≤ d0 + d1 + d2 + d3 + d4 + d5)
    : 5 ≤ d0 + d1 + d2 + d3 + d4 + d5 + d6 := by
  omega

theorem distance5 {m : Nat} {x y : Fin m → Fin 5 → Bool}
    (h : rectangleRule x y) (i j : Fin m) (ij : i < j) :
    3 ≤ gap (y i 0) (y j 0) +
      gap (y i 1) (y j 1) +
      gap (y i 2) (y j 2) +
      gap (y i 3) (y j 3) +
      gap (y i 4) (y j 4) := by
  have h012 := agreement h i j 0 1 2 ij (by decide) (by decide)
  have h013 := agreement h i j 0 1 3 ij (by decide) (by decide)
  have h014 := agreement h i j 0 1 4 ij (by decide) (by decide)
  have h023 := agreement h i j 0 2 3 ij (by decide) (by decide)
  have h024 := agreement h i j 0 2 4 ij (by decide) (by decide)
  have h034 := agreement h i j 0 3 4 ij (by decide) (by decide)
  have h123 := agreement h i j 1 2 3 ij (by decide) (by decide)
  have h124 := agreement h i j 1 2 4 ij (by decide) (by decide)
  have h134 := agreement h i j 1 3 4 ij (by decide) (by decide)
  have h234 := agreement h i j 2 3 4 ij (by decide) (by decide)
  have h0123 := support4 _ _ _ _ h123 h023 h013 h012
  have h0124 := support4 _ _ _ _ h124 h024 h014 h012
  have h0134 := support4 _ _ _ _ h134 h034 h014 h013
  have h0234 := support4 _ _ _ _ h234 h034 h024 h023
  have h1234 := support4 _ _ _ _ h234 h134 h124 h123
  have h01234 := support5 _ _ _ _ _ h1234 h0234 h0134 h0124 h0123
  exact h01234

theorem distance7 {m : Nat} {x y : Fin m → Fin 7 → Bool}
    (h : rectangleRule x y) (i j : Fin m) (ij : i < j) :
    5 ≤ gap (y i 0) (y j 0) +
      gap (y i 1) (y j 1) +
      gap (y i 2) (y j 2) +
      gap (y i 3) (y j 3) +
      gap (y i 4) (y j 4) +
      gap (y i 5) (y j 5) +
      gap (y i 6) (y j 6) := by
  have h012 := agreement h i j 0 1 2 ij (by decide) (by decide)
  have h013 := agreement h i j 0 1 3 ij (by decide) (by decide)
  have h014 := agreement h i j 0 1 4 ij (by decide) (by decide)
  have h015 := agreement h i j 0 1 5 ij (by decide) (by decide)
  have h016 := agreement h i j 0 1 6 ij (by decide) (by decide)
  have h023 := agreement h i j 0 2 3 ij (by decide) (by decide)
  have h024 := agreement h i j 0 2 4 ij (by decide) (by decide)
  have h025 := agreement h i j 0 2 5 ij (by decide) (by decide)
  have h026 := agreement h i j 0 2 6 ij (by decide) (by decide)
  have h034 := agreement h i j 0 3 4 ij (by decide) (by decide)
  have h035 := agreement h i j 0 3 5 ij (by decide) (by decide)
  have h036 := agreement h i j 0 3 6 ij (by decide) (by decide)
  have h045 := agreement h i j 0 4 5 ij (by decide) (by decide)
  have h046 := agreement h i j 0 4 6 ij (by decide) (by decide)
  have h056 := agreement h i j 0 5 6 ij (by decide) (by decide)
  have h123 := agreement h i j 1 2 3 ij (by decide) (by decide)
  have h124 := agreement h i j 1 2 4 ij (by decide) (by decide)
  have h125 := agreement h i j 1 2 5 ij (by decide) (by decide)
  have h126 := agreement h i j 1 2 6 ij (by decide) (by decide)
  have h134 := agreement h i j 1 3 4 ij (by decide) (by decide)
  have h135 := agreement h i j 1 3 5 ij (by decide) (by decide)
  have h136 := agreement h i j 1 3 6 ij (by decide) (by decide)
  have h145 := agreement h i j 1 4 5 ij (by decide) (by decide)
  have h146 := agreement h i j 1 4 6 ij (by decide) (by decide)
  have h156 := agreement h i j 1 5 6 ij (by decide) (by decide)
  have h234 := agreement h i j 2 3 4 ij (by decide) (by decide)
  have h235 := agreement h i j 2 3 5 ij (by decide) (by decide)
  have h236 := agreement h i j 2 3 6 ij (by decide) (by decide)
  have h245 := agreement h i j 2 4 5 ij (by decide) (by decide)
  have h246 := agreement h i j 2 4 6 ij (by decide) (by decide)
  have h256 := agreement h i j 2 5 6 ij (by decide) (by decide)
  have h345 := agreement h i j 3 4 5 ij (by decide) (by decide)
  have h346 := agreement h i j 3 4 6 ij (by decide) (by decide)
  have h356 := agreement h i j 3 5 6 ij (by decide) (by decide)
  have h456 := agreement h i j 4 5 6 ij (by decide) (by decide)
  have h0123 := support4 _ _ _ _ h123 h023 h013 h012
  have h0124 := support4 _ _ _ _ h124 h024 h014 h012
  have h0125 := support4 _ _ _ _ h125 h025 h015 h012
  have h0126 := support4 _ _ _ _ h126 h026 h016 h012
  have h0134 := support4 _ _ _ _ h134 h034 h014 h013
  have h0135 := support4 _ _ _ _ h135 h035 h015 h013
  have h0136 := support4 _ _ _ _ h136 h036 h016 h013
  have h0145 := support4 _ _ _ _ h145 h045 h015 h014
  have h0146 := support4 _ _ _ _ h146 h046 h016 h014
  have h0156 := support4 _ _ _ _ h156 h056 h016 h015
  have h0234 := support4 _ _ _ _ h234 h034 h024 h023
  have h0235 := support4 _ _ _ _ h235 h035 h025 h023
  have h0236 := support4 _ _ _ _ h236 h036 h026 h023
  have h0245 := support4 _ _ _ _ h245 h045 h025 h024
  have h0246 := support4 _ _ _ _ h246 h046 h026 h024
  have h0256 := support4 _ _ _ _ h256 h056 h026 h025
  have h0345 := support4 _ _ _ _ h345 h045 h035 h034
  have h0346 := support4 _ _ _ _ h346 h046 h036 h034
  have h0356 := support4 _ _ _ _ h356 h056 h036 h035
  have h0456 := support4 _ _ _ _ h456 h056 h046 h045
  have h1234 := support4 _ _ _ _ h234 h134 h124 h123
  have h1235 := support4 _ _ _ _ h235 h135 h125 h123
  have h1236 := support4 _ _ _ _ h236 h136 h126 h123
  have h1245 := support4 _ _ _ _ h245 h145 h125 h124
  have h1246 := support4 _ _ _ _ h246 h146 h126 h124
  have h1256 := support4 _ _ _ _ h256 h156 h126 h125
  have h1345 := support4 _ _ _ _ h345 h145 h135 h134
  have h1346 := support4 _ _ _ _ h346 h146 h136 h134
  have h1356 := support4 _ _ _ _ h356 h156 h136 h135
  have h1456 := support4 _ _ _ _ h456 h156 h146 h145
  have h2345 := support4 _ _ _ _ h345 h245 h235 h234
  have h2346 := support4 _ _ _ _ h346 h246 h236 h234
  have h2356 := support4 _ _ _ _ h356 h256 h236 h235
  have h2456 := support4 _ _ _ _ h456 h256 h246 h245
  have h3456 := support4 _ _ _ _ h456 h356 h346 h345
  have h01234 := support5 _ _ _ _ _ h1234 h0234 h0134 h0124 h0123
  have h01235 := support5 _ _ _ _ _ h1235 h0235 h0135 h0125 h0123
  have h01236 := support5 _ _ _ _ _ h1236 h0236 h0136 h0126 h0123
  have h01245 := support5 _ _ _ _ _ h1245 h0245 h0145 h0125 h0124
  have h01246 := support5 _ _ _ _ _ h1246 h0246 h0146 h0126 h0124
  have h01256 := support5 _ _ _ _ _ h1256 h0256 h0156 h0126 h0125
  have h01345 := support5 _ _ _ _ _ h1345 h0345 h0145 h0135 h0134
  have h01346 := support5 _ _ _ _ _ h1346 h0346 h0146 h0136 h0134
  have h01356 := support5 _ _ _ _ _ h1356 h0356 h0156 h0136 h0135
  have h01456 := support5 _ _ _ _ _ h1456 h0456 h0156 h0146 h0145
  have h02345 := support5 _ _ _ _ _ h2345 h0345 h0245 h0235 h0234
  have h02346 := support5 _ _ _ _ _ h2346 h0346 h0246 h0236 h0234
  have h02356 := support5 _ _ _ _ _ h2356 h0356 h0256 h0236 h0235
  have h02456 := support5 _ _ _ _ _ h2456 h0456 h0256 h0246 h0245
  have h03456 := support5 _ _ _ _ _ h3456 h0456 h0356 h0346 h0345
  have h12345 := support5 _ _ _ _ _ h2345 h1345 h1245 h1235 h1234
  have h12346 := support5 _ _ _ _ _ h2346 h1346 h1246 h1236 h1234
  have h12356 := support5 _ _ _ _ _ h2356 h1356 h1256 h1236 h1235
  have h12456 := support5 _ _ _ _ _ h2456 h1456 h1256 h1246 h1245
  have h13456 := support5 _ _ _ _ _ h3456 h1456 h1356 h1346 h1345
  have h23456 := support5 _ _ _ _ _ h3456 h2456 h2356 h2346 h2345
  have h012345 := support6 _ _ _ _ _ _ h12345 h02345 h01345 h01245 h01235 h01234
  have h012346 := support6 _ _ _ _ _ _ h12346 h02346 h01346 h01246 h01236 h01234
  have h012356 := support6 _ _ _ _ _ _ h12356 h02356 h01356 h01256 h01236 h01235
  have h012456 := support6 _ _ _ _ _ _ h12456 h02456 h01456 h01256 h01246 h01245
  have h013456 := support6 _ _ _ _ _ _ h13456 h03456 h01456 h01356 h01346 h01345
  have h023456 := support6 _ _ _ _ _ _ h23456 h03456 h02456 h02356 h02346 h02345
  have h123456 := support6 _ _ _ _ _ _ h23456 h13456 h12456 h12356 h12346 h12345
  have h0123456 := support7 _ _ _ _ _ _ _ h123456 h023456 h013456 h012456 h012356 h012346 h012345
  exact h0123456

theorem capacity5 (a b c d e : Bool) :
    gap a b + gap a c + gap a d + gap a e + gap b c + gap b d + gap b e + gap c d + gap c e + gap d e ≤ 6 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem noK55 (x y : Fin 5 → Fin 5 → Bool)
    (h : rectangleRule x y) : False := by
  have r01 := distance5 h 0 1 (by decide)
  have r02 := distance5 h 0 2 (by decide)
  have r03 := distance5 h 0 3 (by decide)
  have r04 := distance5 h 0 4 (by decide)
  have r12 := distance5 h 1 2 (by decide)
  have r13 := distance5 h 1 3 (by decide)
  have r14 := distance5 h 1 4 (by decide)
  have r23 := distance5 h 2 3 (by decide)
  have r24 := distance5 h 2 4 (by decide)
  have r34 := distance5 h 3 4 (by decide)
  have c0 := capacity5 (y 0 0) (y 1 0) (y 2 0) (y 3 0) (y 4 0)
  have p0 := parity (y 0 0) (y 1 0) (y 2 0)
  have c1 := capacity5 (y 0 1) (y 1 1) (y 2 1) (y 3 1) (y 4 1)
  have p1 := parity (y 0 1) (y 1 1) (y 2 1)
  have c2 := capacity5 (y 0 2) (y 1 2) (y 2 2) (y 3 2) (y 4 2)
  have p2 := parity (y 0 2) (y 1 2) (y 2 2)
  have c3 := capacity5 (y 0 3) (y 1 3) (y 2 3) (y 3 3) (y 4 3)
  have p3 := parity (y 0 3) (y 1 3) (y 2 3)
  have c4 := capacity5 (y 0 4) (y 1 4) (y 2 4) (y 3 4) (y 4 4)
  have p4 := parity (y 0 4) (y 1 4) (y 2 4)
  omega

theorem capacity4 (a b c d : Bool) :
    gap a b + gap a c + gap a d + gap b c + gap b d + gap c d ≤ 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem noK47 (x y : Fin 4 → Fin 7 → Bool)
    (h : rectangleRule x y) : False := by
  have r01 := distance7 h 0 1 (by decide)
  have r02 := distance7 h 0 2 (by decide)
  have r03 := distance7 h 0 3 (by decide)
  have r12 := distance7 h 1 2 (by decide)
  have r13 := distance7 h 1 3 (by decide)
  have r23 := distance7 h 2 3 (by decide)
  have c0 := capacity4 (y 0 0) (y 1 0) (y 2 0) (y 3 0)
  have c1 := capacity4 (y 0 1) (y 1 1) (y 2 1) (y 3 1)
  have c2 := capacity4 (y 0 2) (y 1 2) (y 2 2) (y 3 2)
  have c3 := capacity4 (y 0 3) (y 1 3) (y 2 3) (y 3 3)
  have c4 := capacity4 (y 0 4) (y 1 4) (y 2 4) (y 3 4)
  have c5 := capacity4 (y 0 5) (y 1 5) (y 2 5) (y 3 5)
  have c6 := capacity4 (y 0 6) (y 1 6) (y 2 6) (y 3 6)
  omega

end GirthFourteen

#print axioms GirthFourteen.agreement
#print axioms GirthFourteen.noK55
#print axioms GirthFourteen.noK47
