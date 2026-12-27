import Holes

namespace GirthFourteen

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

def tag (y : Labels) (k : Nat) := y 4 k == y 5 k

def repeatAt (t u a b : Bool) : Nat := ((t != u) && (a == b)).toNat

def compatible (t u a b p q : Bool) : Bool :=
  (p != q) || (!(a && b) && !((a == t) && (b == u)))

theorem compatible_of_rect {x y : Labels} {i k l : Nat}
    (a : Rectangle x y i 4 k l) (b : Rectangle x y i 5 k l) :
    compatible (tag y k) (tag y l) (y i k == y 4 k) (y i l == y 4 l)
      (x i k) (x i l) = true := by
  have small : ∀ p q a b c d e f : Bool,
      2 ≤ gap p q + 1 + gap a c + gap b d →
      2 ≤ gap p q + 1 + gap a e + gap b f →
      compatible (c == e) (d == f) (a == c) (b == d) p q = true := by
    decide +kernel
  unfold Rectangle at *
  have h4 := unitGap (x 4 k) (x 4 l)
  have h5 := unitGap (x 5 k) (x 5 l)
  exact small (x i k) (x i l) (y i k) (y i l) (y 4 k) (y 4 l) (y 5 k) (y 5 l) (by omega) (by omega)

theorem clean : ∀ t0 t1 t2 t3 t4 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 : Bool,
    t0.toNat + t1.toNat + t2.toNat + t3.toNat + t4.toNat ≤ 2 →
    compatible t0 t1 a0 a1 x0 x1 = true →
    compatible t0 t2 a0 a2 x0 x2 = true →
    compatible t0 t3 a0 a3 x0 x3 = true →
    compatible t0 t4 a0 a4 x0 x4 = true →
    compatible t1 t2 a1 a2 x1 x2 = true →
    compatible t1 t3 a1 a3 x1 x3 = true →
    compatible t1 t4 a1 a4 x1 x4 = true →
    compatible t2 t3 a2 a3 x2 x3 = true →
    compatible t2 t4 a2 a4 x2 x4 = true →
    compatible t3 t4 a3 a4 x3 x4 = true →
    (t0 && a0) = false ∧ (t1 && a1) = false ∧ (t2 && a2) = false ∧ (t3 && a3) = false ∧ (t4 && a4) = false := by
  decide +kernel

theorem lower : ∀ t0 t1 t2 t3 t4 a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 : Bool,
    t0.toNat + t1.toNat + t2.toNat + t3.toNat + t4.toNat ≤ 2 →
    compatible t0 t1 a0 a1 x0 x1 = true →
    compatible t0 t2 a0 a2 x0 x2 = true →
    compatible t0 t3 a0 a3 x0 x3 = true →
    compatible t0 t4 a0 a4 x0 x4 = true →
    compatible t1 t2 a1 a2 x1 x2 = true →
    compatible t1 t3 a1 a3 x1 x3 = true →
    compatible t1 t4 a1 a4 x1 x4 = true →
    compatible t2 t3 a2 a3 x2 x3 = true →
    compatible t2 t4 a2 a4 x2 x4 = true →
    compatible t3 t4 a3 a4 x3 x4 = true →
    (t0 && t1 && (x0 == x1)) = false →
    (t0 && t2 && (x0 == x2)) = false →
    (t0 && t3 && (x0 == x3)) = false →
    (t0 && t4 && (x0 == x4)) = false →
    (t1 && t2 && (x1 == x2)) = false →
    (t1 && t3 && (x1 == x3)) = false →
    (t1 && t4 && (x1 == x4)) = false →
    (t2 && t3 && (x2 == x3)) = false →
    (t2 && t4 && (x2 == x4)) = false →
    (t3 && t4 && (x3 == x4)) = false →
    1 + (t0.toNat + t1.toNat + t2.toNat + t3.toNat + t4.toNat) ≤
      repeatAt t0 t1 x0 x1 +
      repeatAt t0 t2 x0 x2 +
      repeatAt t0 t3 x0 x3 +
      repeatAt t0 t4 x0 x4 +
      repeatAt t1 t2 x1 x2 +
      repeatAt t1 t3 x1 x3 +
      repeatAt t1 t4 x1 x4 +
      repeatAt t2 t3 x2 x3 +
      repeatAt t2 t4 x2 x4 +
      repeatAt t3 t4 x3 x4 := by
  decide +kernel

def CleanCell (y : Labels) (i k : Nat) : Prop :=
  (tag y k && (y i k == y 4 k)) = false

theorem atTag {y : Labels} {i j k : Nat}
    (a : CleanCell y i k) (b : CleanCell y j k) (t : tag y k = true) :
    gap (y i k) (y j k) = 0 := by
  unfold CleanCell at *
  rw [t] at a b
  revert a b
  generalize y i k = p
  generalize y j k = q
  generalize y 4 k = r
  cases p <;> cases q <;> cases r <;> decide

theorem separated {x y : Labels} {i j k l : Nat} (a : CleanCell y i k)
    (b : CleanCell y j k) (c : CleanCell y i l) (d : CleanCell y j l)
    (h : Rectangle x y i j k l) :
    (tag y k && tag y l && (x i k == x i l)) = false ∧
    (tag y k && tag y l && (x j k == x j l)) = false ∧
    repeatAt (tag y k) (tag y l) (x i k) (x i l) +
    repeatAt (tag y k) (tag y l) (x j k) (x j l) ≤ gap (tag y k) (tag y l) := by
  have small : ∀ t u p q r s : Bool, 2 ≤ gap p q + gap r s +
      (if t then 0 else 1) + (if u then 0 else 1) →
    (t && u && (p == q)) = false ∧ (t && u && (r == s)) = false ∧
    repeatAt t u p q + repeatAt t u r s ≤ gap t u := by decide +kernel
  have weak : ∀ m, CleanCell y i m → CleanCell y j m →
      gap (y i m) (y j m) ≤ (if tag y m then 0 else 1) := by
    intro m e f
    split
    · exact Nat.le_of_eq (atTag e f (by assumption))
    · exact unitGap _ _
  have wk := weak k a b
  have wl := weak l c d
  unfold Rectangle at h
  exact small (tag y k) (tag y l) (x i k) (x i l) (x j k) (x j l) (by omega)

theorem oneOfThree (a b c d : Nat) (ab : a+b ≤ d) (ac : a+c ≤ d)
    (bc : b+c ≤ d) (hd : d ≤ 1) : a+b+c ≤ d := by omega

theorem oneOfFour (a b c e d : Nat) (ab : a+b ≤ d) (ac : a+c ≤ d)
    (ae : a+e ≤ d) (bc : b+c ≤ d) (be : b+e ≤ d) (ce : c+e ≤ d)
    (hd : d ≤ 1) : a+b+c+e ≤ d := by omega

theorem upper : ∀ a b c d e f : Bool,
    gap a b +
      gap a c +
      gap a d +
      gap a e +
      gap a f +
      gap b c +
      gap b d +
      gap b e +
      gap b f +
      gap c d +
      gap c e +
      gap c f +
      gap d e +
      gap d f +
      gap e f ≤
      3 + 3 * (a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat) := by
  decide +kernel

theorem compTag (y : Labels) (k : Nat) :
    (tag y k).toNat + gap (y 4 k) (y 5 k) = 1 := by
  unfold tag
  cases y 4 k <;> cases y 5 k <;> decide

theorem twoTags {x y : Labels} (h : DiagonalRule 6 4 x y) :
    (tag y 0).toNat + (tag y 1).toNat + (tag y 2).toNat + (tag y 3).toNat + (tag y 4).toNat + (tag y 5).toNat ≤ 2 := by
  have r01 := (h 4 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r02 := (h 4 5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r03 := (h 4 5 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r04 := (h 4 5 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r05 := (h 4 5 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r12 := (h 4 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r13 := (h 4 5 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r14 := (h 4 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r15 := (h 4 5 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r23 := (h 4 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r24 := (h 4 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r25 := (h 4 5 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r34 := (h 4 5 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r35 := (h 4 5 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have r45 := (h 4 5 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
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
  have c0 := compTag y 0
  have c1 := compTag y 1
  have c2 := compTag y 2
  have c3 := compTag y 3
  have c4 := compTag y 4
  have c5 := compTag y 5
  omega

theorem noFourDisjoint (x y : Labels) (h : DiagonalRule 6 4 x y) : False := by
  have t := twoTags h
  have t0 : (tag y 1).toNat + (tag y 2).toNat + (tag y 3).toNat + (tag y 4).toNat + (tag y 5).toNat ≤ 2 := by omega
  have p012 := compatible_of_rect (h 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p013 := compatible_of_rect (h 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p014 := compatible_of_rect (h 0 4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p015 := compatible_of_rect (h 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p023 := compatible_of_rect (h 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p024 := compatible_of_rect (h 0 4 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p025 := compatible_of_rect (h 0 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p034 := compatible_of_rect (h 0 4 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p035 := compatible_of_rect (h 0 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p045 := compatible_of_rect (h 0 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 0 5 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨c01, c02, c03, c04, c05⟩ := clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t0
    p012 p013 p014 p015 p023 p024 p025 p034 p035 p045
  have t1 : (tag y 0).toNat + (tag y 2).toNat + (tag y 3).toNat + (tag y 4).toNat + (tag y 5).toNat ≤ 2 := by omega
  have p102 := compatible_of_rect (h 1 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p103 := compatible_of_rect (h 1 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p104 := compatible_of_rect (h 1 4 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p105 := compatible_of_rect (h 1 4 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p123 := compatible_of_rect (h 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p124 := compatible_of_rect (h 1 4 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p125 := compatible_of_rect (h 1 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p134 := compatible_of_rect (h 1 4 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p135 := compatible_of_rect (h 1 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p145 := compatible_of_rect (h 1 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 1 5 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨c10, c12, c13, c14, c15⟩ := clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t1
    p102 p103 p104 p105 p123 p124 p125 p134 p135 p145
  have t2 : (tag y 0).toNat + (tag y 1).toNat + (tag y 3).toNat + (tag y 4).toNat + (tag y 5).toNat ≤ 2 := by omega
  have p201 := compatible_of_rect (h 2 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p203 := compatible_of_rect (h 2 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p204 := compatible_of_rect (h 2 4 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p205 := compatible_of_rect (h 2 4 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p213 := compatible_of_rect (h 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p214 := compatible_of_rect (h 2 4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p215 := compatible_of_rect (h 2 4 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p234 := compatible_of_rect (h 2 4 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p235 := compatible_of_rect (h 2 4 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p245 := compatible_of_rect (h 2 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 2 5 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨c20, c21, c23, c24, c25⟩ := clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t2
    p201 p203 p204 p205 p213 p214 p215 p234 p235 p245
  have t3 : (tag y 0).toNat + (tag y 1).toNat + (tag y 2).toNat + (tag y 4).toNat + (tag y 5).toNat ≤ 2 := by omega
  have p301 := compatible_of_rect (h 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p302 := compatible_of_rect (h 3 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p304 := compatible_of_rect (h 3 4 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p305 := compatible_of_rect (h 3 4 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p312 := compatible_of_rect (h 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p314 := compatible_of_rect (h 3 4 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p315 := compatible_of_rect (h 3 4 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p324 := compatible_of_rect (h 3 4 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p325 := compatible_of_rect (h 3 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have p345 := compatible_of_rect (h 3 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (h 3 5 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨c30, c31, c32, c34, c35⟩ := clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t3
    p301 p302 p304 p305 p312 p314 p315 p324 p325 p345
  have s2301 := separated c20 c30 c21 c31
    (h 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap01 := s2301.2.2
  have s1302 := separated c10 c30 c12 c32
    (h 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap02 := s1302.2.2
  have s1203 := separated c10 c20 c13 c23
    (h 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap03 := s1203.2.2
  have s1204 := separated c10 c20 c14 c24
    (h 1 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s1304 := separated c10 c30 c14 c34
    (h 1 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s2304 := separated c20 c30 c24 c34
    (h 2 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap04 := oneOfThree _ _ _ _
    s1204.2.2 s1304.2.2 s2304.2.2 (unitGap _ _)
  have s1205 := separated c10 c20 c15 c25
    (h 1 2 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s1305 := separated c10 c30 c15 c35
    (h 1 3 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s2305 := separated c20 c30 c25 c35
    (h 2 3 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap05 := oneOfThree _ _ _ _
    s1205.2.2 s1305.2.2 s2305.2.2 (unitGap _ _)
  have s0312 := separated c01 c31 c02 c32
    (h 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap12 := s0312.2.2
  have s0213 := separated c01 c21 c03 c23
    (h 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap13 := s0213.2.2
  have s0214 := separated c01 c21 c04 c24
    (h 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s0314 := separated c01 c31 c04 c34
    (h 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s2314 := separated c21 c31 c24 c34
    (h 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap14 := oneOfThree _ _ _ _
    s0214.2.2 s0314.2.2 s2314.2.2 (unitGap _ _)
  have s0215 := separated c01 c21 c05 c25
    (h 0 2 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s0315 := separated c01 c31 c05 c35
    (h 0 3 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s2315 := separated c21 c31 c25 c35
    (h 2 3 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap15 := oneOfThree _ _ _ _
    s0215.2.2 s0315.2.2 s2315.2.2 (unitGap _ _)
  have s0123 := separated c02 c12 c03 c13
    (h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap23 := s0123.2.2
  have s0124 := separated c02 c12 c04 c14
    (h 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s0324 := separated c02 c32 c04 c34
    (h 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s1324 := separated c12 c32 c14 c34
    (h 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap24 := oneOfThree _ _ _ _
    s0124.2.2 s0324.2.2 s1324.2.2 (unitGap _ _)
  have s0125 := separated c02 c12 c05 c15
    (h 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s0325 := separated c02 c32 c05 c35
    (h 0 3 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s1325 := separated c12 c32 c15 c35
    (h 1 3 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap25 := oneOfThree _ _ _ _
    s0125.2.2 s0325.2.2 s1325.2.2 (unitGap _ _)
  have s0134 := separated c03 c13 c04 c14
    (h 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s0234 := separated c03 c23 c04 c24
    (h 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s1234 := separated c13 c23 c14 c24
    (h 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap34 := oneOfThree _ _ _ _
    s0134.2.2 s0234.2.2 s1234.2.2 (unitGap _ _)
  have s0135 := separated c03 c13 c05 c15
    (h 0 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s0235 := separated c03 c23 c05 c25
    (h 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s1235 := separated c13 c23 c15 c25
    (h 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap35 := oneOfThree _ _ _ _
    s0135.2.2 s0235.2.2 s1235.2.2 (unitGap _ _)
  have s0145 := separated c04 c14 c05 c15
    (h 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s0245 := separated c04 c24 c05 c25
    (h 0 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s0345 := separated c04 c34 c05 c35
    (h 0 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s1245 := separated c14 c24 c15 c25
    (h 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s1345 := separated c14 c34 c15 c35
    (h 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s2345 := separated c24 c34 c25 c35
    (h 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have cap45 := oneOfFour _ _ _ _ _
    s0145.2.2 s0245.2.2 s0345.2.2 s1245.2.2 s1345.2.2 s2345.2.2 (unitGap _ _)
  have low0 := lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t0
    p012 p013 p014 p015 p023 p024 p025 p034 p035 p045
    s0312.1 s0213.1 s0214.1 s0215.1 s0123.1 s0124.1 s0125.1 s0134.1 s0135.1 s0145.1
  have low1 := lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t1
    p102 p103 p104 p105 p123 p124 p125 p134 p135 p145
    s1302.1 s1203.1 s1204.1 s1205.1 s0123.2.1 s0124.2.1 s0125.2.1 s0134.2.1 s0135.2.1 s0145.2.1
  have low2 := lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t2
    p201 p203 p204 p205 p213 p214 p215 p234 p235 p245
    s2301.1 s1203.2.1 s1204.2.1 s1205.2.1 s0213.2.1 s0214.2.1 s0215.2.1 s0234.2.1 s0235.2.1 s0245.2.1
  have low3 := lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t3
    p301 p302 p304 p305 p312 p314 p315 p324 p325 p345
    s2301.2.1 s1302.2.1 s1304.2.1 s1305.2.1 s0312.2.1 s0314.2.1 s0315.2.1 s0324.2.1 s0325.2.1 s0345.2.1
  have lo := (Nat.add_le_add (Nat.add_le_add low0 low1) (Nat.add_le_add low2 low3))
  have hi := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cap01 (Nat.add_le_add cap02 cap03)) (Nat.add_le_add (Nat.add_le_add cap04 cap05) (Nat.add_le_add cap12 cap13))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cap14 cap15) (Nat.add_le_add cap23 cap24)) (Nat.add_le_add (Nat.add_le_add cap25 cap34) (Nat.add_le_add cap35 cap45))))
  have lim := upper (tag y 0) (tag y 1) (tag y 2) (tag y 3) (tag y 4) (tag y 5)
  clear t t0 p012 p013 p014 p015 p023 p024 p025 p034
  clear p035 p045 t1 p102 p103 p104 p105 p123 p124 p125
  clear p134 p135 p145 t2 p201 p203 p204 p205 p213 p214
  clear p215 p234 p235 p245 t3 p301 p302 p304 p305 p312
  clear p314 p315 p324 p325 p345 s2301 cap01 s1302 cap02 s1203
  clear cap03 s1204 s1304 s2304 cap04 s1205 s1305 s2305 cap05 s0312
  clear cap12 s0213 cap13 s0214 s0314 s2314 cap14 s0215 s0315 s2315
  clear cap15 s0123 cap23 s0124 s0324 s1324 cap24 s0125 s0325 s1325
  clear cap25 s0134 s0234 s1234 cap34 s0135 s0235 s1235 cap35 s0145
  clear s0245 s0345 s1245 s1345 s2345 cap45 low0 low1 low2 low3
  clear c01 c02 c03 c04 c05 c10 c12 c13 c14 c15
  clear c20 c21 c23 c24 c25 c30 c31 c32 c34 c35
  omega

#print axioms noFourDisjoint

end GirthFourteen
