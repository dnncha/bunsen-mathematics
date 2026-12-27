import Examples

namespace GirthFourteen

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def survives (g : Graph) (r a x : Nat) :=
  x != a && x != a+1 && (decide (x < r) ||
    !((g x).any fun y => y == a || y == a+1 ||
      (decide (r ≤ y) && ((g y).contains a || (g y).contains (a+1)))))

def Deletion (g : Graph) (n r a : Nat) (h : Graph) :=
  let keep := survives g r a
  a+1 < r ∧ a+1 ∈ g a ∧
  ∃ u : Nat → Nat, ((List.range (n-10)).map u).Perm ((List.range n).filter keep) ∧
    ((List.range (r-2)).map u).Perm ((List.range r).filter keep) ∧
    ∀ x < n-10, ((h x).map u).Perm ((g (u x)).filter keep)

def deleteTest (g : Graph) (n r a : Nat) (h : Graph) :=
  let keep := survives g r a
  let xs := (List.range n).filter keep
  let u := fun i => xs.getD i 0
  decide (a+1 < r) && (g a).contains (a+1) &&
    ((List.range (n-10)).map u).isPerm xs &&
    ((List.range (r-2)).map u).isPerm ((List.range r).filter keep) &&
    (List.range (n-10)).all fun x => ((h x).map u).isPerm ((g (u x)).filter keep)

theorem deletionOfTest {g h : Graph} {n r a : Nat} (e : deleteTest g n r a h = true) :
    Deletion g n r a h := by
  simp only [deleteTest,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff,
    List.isPerm_iff,List.all_eq_true,List.mem_range] at e
  exact ⟨e.1.1.1.1,e.1.1.1.2,_,e.1.1.2,e.1.2,e.2⟩

theorem deletionChain :
    Deletion g88same 88 24 10 g78 ∧ Deletion g88different 88 24 10 g78 ∧
    Deletion g78 78 22 8 g68A ∧ Deletion g78 78 22 20 g68B ∧
    Deletion g68A 68 20 18 g58 ∧ Deletion g68B 68 20 8 g58 := by
  refine ⟨deletionOfTest ?_,deletionOfTest ?_,deletionOfTest ?_,
    deletionOfTest ?_,deletionOfTest ?_,deletionOfTest ?_⟩ <;> decide +kernel

#print axioms deletionChain

end GirthFourteen
