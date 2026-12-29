import Count
import Strict

namespace GirthFourteen

def sameAt (r m : Relation) (i j k : Nat) :=
  r k i && r k j && (m k i == m k j)

def hits (r m : Relation) (b : Bool) (k i : Nat) :=
  r k i && (m k i == b)

def score (r m : Relation) : List Nat → List Nat → Nat
  | [], _ => 0
  | i::is, cs => arcs (sameAt r m i) is cs + score r m is cs

theorem singleSplit (r m : Relation) (i k : Nat) (rs cs : List Nat) :
    arcs (sameAt r m i) rs (k::cs) =
      (rs.filter (fun j => sameAt r m i j k)).length + arcs (sameAt r m i) rs cs := by
  induction rs with
  | nil => simp [arcs]
  | cons j js ih =>
    rw [arcs,ih,arcs]
    cases h : sameAt r m i j k <;> simp [h] <;> omega

theorem scoreSplit (r m : Relation) (k : Nat) (rs cs : List Nat) :
    score r m rs (k::cs) = score r m rs [k] + score r m rs cs := by
  induction rs with
  | nil => rfl
  | cons i is ih =>
    have zero : arcs (sameAt r m i) is [] = 0 := by
      exact Nat.eq_zero_of_le_zero (by simpa using
        (show arcs (sameAt r m i) is [] ≤ 0 * is.length from arcs_le (by simp)))
    rw [score,score,score,singleSplit,singleSplit,ih,zero]
    omega

theorem oneScore (r m : Relation) (k : Nat) (rs : List Nat) :
    let a := (rs.filter (hits r m true k)).length
    let b := (rs.filter (hits r m false k)).length
    2 * score r m rs [k] + (rs.filter (r k)).length = a*a + b*b ∧
    (rs.filter (r k)).length = a+b := by
  simp only
  induction rs with
  | nil => simp [score]
  | cons i is ih =>
    rw [score,singleSplit]
    have zero : arcs (sameAt r m i) is [] = 0 := by
      simpa using (show arcs (sameAt r m i) is [] ≤ 0 * is.length from arcs_le (by simp))
    rw [zero]
    have t : hits r m true k = fun j => r k j && m k j := by funext j; simp [hits]
    have b : hits r m false k = fun j => r k j && !m k j := by funext j; simp [hits]
    have nil : is.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    rw [t,b] at ih ⊢
    cases e : r k i <;> cases f : m k i <;>
      simp [sameAt,nil,e,f,Nat.add_mul,Nat.mul_add] at ih ⊢ <;> omega

theorem floorLine (a : Nat) : 5*a ≤ a*a+6 := by
  by_cases h : a ≤ 4
  · have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  · have := Nat.mul_le_mul_right a (show 5 ≤ a by omega)
    omega

theorem scoreLow (r m : Relation) (rs cs : List Nat) :
    2 * arcs r cs rs ≤ score r m rs cs + 6*cs.length := by
  induction cs with
  | nil => simp [arcs]
  | cons k ks ih =>
    have h := oneScore r m k rs
    have := floorLine (rs.filter (hits r m true k)).length
    have := floorLine (rs.filter (hits r m false k)).length
    rw [scoreSplit,arcs,List.length_cons]
    omega

theorem atMostTwo {a : List Nat} (nd : a.Nodup) (f : Nat → Bool)
    (diff : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → f i ≠ f j) : a.length ≤ 2 := by
  match a with
  | [] | [_] | [_,_] => simp
  | i::j::k::t =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have u := diff i (by simp) j (by simp) nd.1.1
    have v := diff i (by simp) k (by simp) nd.1.2.1
    have w := diff j (by simp) k (by simp) nd.2.1.1
    cases a : f i <;> cases b : f j <;> cases c : f k <;> simp_all

theorem scoreHigh {r m : Relation} {p rs cs : List Nat}
    (sym : ∀ i j, r i j = r j i) (law : Marked r m p)
    (dr : rs.Nodup) (dc : cs.Nodup) (u : rs ⊆ p) (v : cs ⊆ p) :
    score r m rs cs + rs.length ≤ rs.length * rs.length := by
  induction rs with
  | nil => simp [score]
  | cons i is ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp dr
    have sub : is ⊆ p := fun _ h => u (by simp [h])
    have rest := ih nd sub
    have cap : arcs (sameAt r m i) is cs ≤ 2*is.length := by
      apply arcs_le
      intro j hj
      apply atMostTwo (dc.sublist (List.filter_sublist _)) (m i)
      intro k hk l hl ne eq
      simp only [List.mem_filter,sameAt,Bool.and_eq_true,beq_iff_eq] at hk hl
      have t := law i (u (by simp)) j (sub hj) k (v hk.1) l (v hl.1)
        (fun e => fresh (e ▸ hj)) ne ((sym i k).trans hk.2.1.1)
        ((sym i l).trans hl.2.1.1) ((sym j k).trans hk.2.1.2) ((sym j l).trans hl.2.1.2)
      simp [gap,eq,hk.2.2,hl.2.2] at t
      split at t <;> omega
    rw [score,List.length_cons,Nat.succ_mul,Nat.mul_succ]
    omega

theorem rectangleLimit {r m : Relation} {p rs cs : List Nat}
    (sym : ∀ i j, r i j = r j i) (law : Marked r m p)
    (dr : rs.Nodup) (dc : cs.Nodup) (u : rs ⊆ p) (v : cs ⊆ p) :
    2*arcs r cs rs + rs.length ≤ rs.length*rs.length + 6*cs.length := by
  have := scoreHigh sym law dr dc u v
  have := scoreLow r m rs cs
  omega

theorem noSquare {r m : Relation} {p a d : List Nat} (law : Marked r m p)
    (da : a.Nodup) (dd : d.Nodup) (sa : a ⊆ p) (sd : d ⊆ p)
    (la : 5 ≤ a.length) (ld : 5 ≤ d.length)
    (adj : ∀ i ∈ a, ∀ j ∈ d, r i j = true) : False := by
  obtain ⟨f,hf,fi⟩ := pickFive (List.Sublist.refl _) la da
  obtain ⟨g,hg,gi⟩ := pickFive (List.Sublist.refl _) ld dd
  apply noK55 (fun i j => m (f i) (g j)) (fun i j => m (g j) (f i))
  intro i j k l ij kl
  exact law _ (sa (hf i)) _ (sa (hf j)) _ (sd (hg k)) _ (sd (hg l)) (fi _ _ ij) (gi _ _ kl)
    (adj _ (hf i) _ (hg k)) (adj _ (hf i) _ (hg l))
    (adj _ (hf j) _ (hg k)) (adj _ (hf j) _ (hg l))

#print axioms rectangleLimit
end GirthFourteen
