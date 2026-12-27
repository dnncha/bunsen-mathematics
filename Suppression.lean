import Cycles
import Dense

namespace GirthFourteen

def suppress (r m : Relation) (p : List Nat) : Matched :=
  ⟨p,fun i j => if r i j then [(m i j,m j i)] else []⟩

theorem crossing {r : Relation} {p : List Nat} (a : Stable r p) {i j : Nat}
    (hi : i ∈ p) (e : r i j = true) : j ∉ p := fun hj => by simp [a i hi j hj] at e

theorem colored {r : Relation} {p x y : List Nat} (perm : p.Perm (x++y))
    (sx : Stable r x) (sy : Stable r y) :
    ∃ c : Nat → Bool, ∀ i ∈ p, ∀ j ∈ p, r i j = true → c i ≠ c j := by
  refine ⟨fun i => x.contains i,?_⟩
  intro i hi j hj e eq
  dsimp at eq
  have same : i ∈ x ↔ j ∈ x := by rw [← List.contains_iff,← List.contains_iff,eq]
  by_cases mem : i ∈ x
  · exact crossing sx mem e (same.mp mem)
  have a := (List.mem_append.mp (perm.subset hi)).resolve_left mem
  have b := (List.mem_append.mp (perm.subset hj)).resolve_left (fun h => mem (same.mpr h))
  exact crossing sy a e b

theorem suppressedStep {r m : Relation} {p : List Nat} {a b : Visit}
    (e : (suppress r m p).step a b) :
    a.pair ∈ p ∧ r a.pair b.pair = true ∧ a.leave = m a.pair b.pair ∧ b.enter = m b.pair a.pair := by
  obtain ⟨mem,link⟩ := e
  refine ⟨mem,?_⟩
  cases h : r a.pair b.pair <;> simp [suppress,h] at link ⊢
  exact link

theorem noBack {r m : Relation} {p : List Nat} {a b c : Visit}
    (ab : (suppress r m p).step a b) (bc : (suppress r m p).step b c) (dis : a.apart c) :
    a.pair ≠ c.pair := by
  intro eq
  obtain ⟨v,_,ne⟩ := dis.resolve_left (fun n => n eq)
  have l := (suppressedStep ab).2.2.1
  have t := (suppressedStep bc).2.2.2
  exact ne (by rw [v,l,t,eq])

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192

theorem suppressionGirth {r m : Relation} {p : List Nat} (q : QuotientData r p [])
    (law : Law r m p) (f : Nat → Bool) (diff : ∀ i ∈ p, ∀ j ∈ p, r i j = true → f i ≠ f j) :
    (suppress r m p).cycleRule := by
  intro a l e distinct size
  have flip {a b : Visit} (ab : (suppress r m p).step a b) (hb : b.pair ∈ p) :
      f a.pair ≠ f b.pair := diff _ ab.1 _ hb (suppressedStep ab).2.1
  match l with
  | [] =>
    simp [Visit.total,Visit.cost] at size
    split at size <;> omega
  | [b] =>
    obtain ⟨ab,ba⟩ := e
    obtain ⟨_,_,u,v⟩ := suppressedStep ab
    obtain ⟨_,_,w,z⟩ := suppressedStep ba
    simp [Visit.total,Visit.cost,u,v,w,z] at size
  | [b,c] =>
    obtain ⟨ab,bc,ca⟩ := e
    have odd : ∀ x y z : Bool, x ≠ y → y ≠ z → z ≠ x → False := by decide
    exact False.elim (odd _ _ _ (flip ab bc.1) (flip bc ca.1) (flip ca ab.1))
  | [b,c,d] =>
    obtain ⟨ab,bc,cd,da⟩ := e
    have ac := noBack ab bc ((List.pairwise_cons.mp distinct).1 _ (by simp))
    have bd := noBack bc cd ((List.pairwise_cons.mp (List.pairwise_cons.mp distinct).2).1 _ (by simp))
    obtain ⟨ha,e1,a1,b1⟩ := suppressedStep ab
    obtain ⟨hb,e2,b2,c1⟩ := suppressedStep bc
    obtain ⟨hc,e3,c2,d1⟩ := suppressedStep cd
    obtain ⟨hd,e4,d2,a2⟩ := suppressedStep da
    have rule := law _ ha _ hc _ hb _ hd ac bd e1 ((q.sym _ _).trans e4) ((q.sym _ _).trans e2) e3
    have cost : ∀ a b c d e f g h : Bool,
        changes (a != b) (c != d) (e != f) (g != h) = true →
        6 ≤ ((if b = a then 1 else 2) + ((if e = f then 1 else 2) +
         ((if c = d then 1 else 2) + ((if h = g then 1 else 2) + 0)))) := by decide +kernel
    refine ⟨?_,by simp⟩
    simp only [Visit.total,Visit.cost,a1,b1,b2,c1,c2,d1,d2,a2]
    exact cost _ _ _ _ _ _ _ _ rule
  | [b,c,d,z] =>
    obtain ⟨ab,bc,cd,dz,za⟩ := e
    have odd : ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by decide
    exact False.elim (odd _ _ _ _ _ (flip ab bc.1) (flip bc cd.1) (flip cd dz.1)
      (flip dz za.1) (flip za ab.1))
  | b::c::d::e::z::l =>
    have := Visit.lower (a::b::c::d::e::z::l)
    simp only [List.length_cons] at this ⊢
    omega

end GirthFourteen
