import MatchingBound
import Conclusion

namespace GirthFourteen
namespace Matched

def EdgeMaximum (k e : Nat) :=
  (∃ D : Matched, D.Qualifies ∧ D.pairs.length = k ∧ D.edges = e) ∧
  ∀ D : Matched, D.Qualifies → D.pairs.length = k → D.edges ≤ e

theorem optimum {D : Matched} {k e : Nat} (h : D.Qualifies)
    (card : D.pairs.length = k) (sz : 2*e + 32 = 10*k) :
    D.edges = e ↔ D.Optimal k := by
  obtain ⟨z,hz⟩ := twiceArcs h.triangleFree.sym h.triangleFree.loopless D.pairs
  have eq := h.sizeEq
  unfold edges
  exact ⟨fun _ => ⟨h,card,by omega⟩,fun a => by have := a.2.2; omega⟩

theorem matchResult {k e : Nat} {a b : Graph}
    (lo : 9 ≤ k) (hi : k ≤ 12) (sz : 2*e + 32 = 10*k)
    (ga : Eligible a (2*e) (2*k)) (gb : Eligible b (2*e) (2*k))
    (different : k = 10 ∨ k = 12 → ¬ Isomorphic b a (2*e)) :
    EdgeMaximum k e ∧ Bijection (2*e) k := by
  have onto := project lo hi sz
  obtain ⟨D,d,_⟩ := onto a ga
  refine ⟨⟨⟨D,d.1,d.2.1,(optimum d.1 d.2.1 sz).mpr d⟩,?_⟩,
    bijectionOfReps ga gb different onto (limitClasses lo hi)⟩
  intro E ok card
  have le := (bound ok card lo hi).1
  unfold edges
  omega

end Matched

open Matched in
theorem corollary2 :
    (EdgeMaximum 9 29 ∧ Bijection 58 9) ∧
    (EdgeMaximum 10 34 ∧ Bijection 68 10) ∧
    (EdgeMaximum 11 39 ∧ Bijection 78 11) ∧
    (EdgeMaximum 12 44 ∧ Bijection 88 12) :=
  ⟨matchResult (k := 9) (e := 29) (by decide) (by decide) (by decide)
      g58_eligible g58_eligible (by intro h; omega),
    matchResult (k := 10) (e := 34) (by decide) (by decide) (by decide)
      g68A_eligible g68B_eligible (fun _ => distinct68),
    matchResult (k := 11) (e := 39) (by decide) (by decide) (by decide)
      g78_eligible g78_eligible (by intro h; omega),
    matchResult (k := 12) (e := 44) (by decide) (by decide) (by decide)
      g88same_eligible g88different_eligible (fun _ => distinct88)⟩

#print axioms Matched.optimum
#print axioms corollary2

end GirthFourteen
