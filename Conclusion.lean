import Classification
import Isomorphism

namespace GirthFourteen

theorem sameForm {g h : Graph} {n k : Nat} {v : Bool}
    (a : Form g n k v) (b : Form h n k v) : Isomorphic g h n := by
  obtain ⟨_,_,p,F,full,rs,cs,pa,sr,sc,ca⟩ := a
  obtain ⟨_,_,_,G,all,xs,ys,pb,_,_,cb⟩ := b
  have nd : p.Nodup := by simpa using F.sets.unique
  obtain ⟨f,s,iso⟩ := relabel nd F.edge_sym G.edge_sym pa pb sr sc ca cb (standardDistinct k v)
  exact Packing.liftRelabel full all iso

theorem sole {g a : Graph} {n k : Nat} (h : Eligible g n (2*k)) (rep : Eligible a n (2*k))
    (lo : 9 ≤ k) (hi : k ≤ 12) (eq : n+32 = 10*k) (odd : k ≠ 10 ∧ k ≠ 12) :
    Isomorphic g a n := by
  have one {b : Graph} (e : Eligible b n (2*k)) : Form b n k false := by
    obtain ⟨v,imp,f⟩ := classify e lo hi eq
    cases v with
    | false => exact f
    | true => have := imp rfl; omega
  exact sameForm (one h) (one rep)

theorem eitherClass {g a b : Graph} {n k : Nat} (h : Eligible g n (2*k))
    (one : Eligible a n (2*k)) (two : Eligible b n (2*k)) (diff : ¬ Isomorphic b a n)
    (lo : 9 ≤ k) (hi : k ≤ 12) (eq : n+32 = 10*k) :
    Isomorphic g a n ∨ Isomorphic g b n := by
  obtain ⟨u,_,ga⟩ := classify h lo hi eq
  obtain ⟨v,_,aa⟩ := classify one lo hi eq
  obtain ⟨w,_,ba⟩ := classify two lo hi eq
  have ne : w ≠ v := fun e => diff (sameForm (e ▸ ba : Form b n k v) aa)
  have choose : ∀ a b c : Bool, c ≠ b → a = b ∨ a = c := by decide
  have pick := choose u v w ne
  rcases pick with rfl | rfl
  · exact .inl (sameForm ga aa)
  · exact .inr (sameForm ga ba)

theorem classes18 {g : Graph} (h : Eligible g 58 18) : Isomorphic g g58 58 :=
  sole (k := 9) h g58_eligible (by decide) (by decide) (by decide) (by decide)

theorem classes20 {g : Graph} (h : Eligible g 68 20) :
    Isomorphic g g68A 68 ∨ Isomorphic g g68B 68 :=
  eitherClass (k := 10) h g68A_eligible g68B_eligible distinct68 (by decide) (by decide) (by decide)

theorem classes22 {g : Graph} (h : Eligible g 78 22) : Isomorphic g g78 78 :=
  sole (k := 11) h g78_eligible (by decide) (by decide) (by decide) (by decide)

theorem classes24 {g : Graph} (h : Eligible g 88 24) :
    Isomorphic g g88same 88 ∨ Isomorphic g g88different 88 :=
  eitherClass (k := 12) h g88same_eligible g88different_eligible distinct88
    (by decide) (by decide) (by decide)

def OneClass (r n : Nat) (a : Graph) := Maximum r n ∧ Eligible a n r ∧
  ∀ g, Eligible g n r → Isomorphic g a n

def TwoClasses (r n : Nat) (a b : Graph) := Maximum r n ∧ Eligible a n r ∧ Eligible b n r ∧
  ¬ Isomorphic b a n ∧ ∀ g, Eligible g n r → Isomorphic g a n ∨ Isomorphic g b n

theorem theorem1 :
    (∀ m ≥ 4, (∀ n g, Eligible g n (2*m) → n ≤ 2*m + 2*(m*m/4)) ∧
      (Maximum (2*m) (2*m + 2*(m*m/4)) ↔ m ≤ 9)) ∧
    OneClass 18 58 g58 ∧ TwoClasses 20 68 g68A g68B ∧
    OneClass 22 78 g78 ∧ TwoClasses 24 88 g88same g88different ∧
    (∀ m n g, 9 ≤ m → m ≤ 12 → n+32 = 10*m → Eligible g n (2*m) →
      ∃ s, Dominates g n s ∧ s.length = 2*m ∧ Paired g s ∧
        ∀ t, Dominates g n t → t.length ≤ 2*m → t.Perm s) :=
  ⟨fun m hm => ⟨fun _ _ h => (quadratic h).1,ceilingIff m hm⟩,
    ⟨maximum18,g58_eligible,fun _ => classes18⟩,
    ⟨maximum20,g68A_eligible,g68B_eligible,distinct68,fun _ => classes20⟩,
    ⟨maximum22,g78_eligible,fun _ => classes22⟩,
    ⟨maximum24,g88same_eligible,g88different_eligible,distinct88,fun _ => classes24⟩,
    fun _ _ _ lo hi eq h => uniqueAtMaximum h lo hi eq⟩

#print axioms classes18
#print axioms classes20
#print axioms classes22
#print axioms classes24
#print axioms theorem1

end GirthFourteen
