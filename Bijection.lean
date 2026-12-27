import Correspondence

namespace GirthFourteen
namespace Matched

def Bijection (n k : Nat) :=
  (∀ g, Eligible g n (2*k) → ∃ D : Matched, D.Optimal k ∧ Projects g n k D) ∧
  (∀ D : Matched, D.Optimal k → ∃ g, Eligible g n (2*k) ∧ Projects g n k D) ∧
  (∀ g h D E, Eligible g n (2*k) → Eligible h n (2*k) → Optimal D k → Optimal E k →
    Projects g n k D → Projects h n k E → (Isomorphic g h n ↔ D.Iso E))

theorem bijectionOfReps {n k : Nat} {a b : Graph}
    (ga : Eligible a n (2*k)) (gb : Eligible b n (2*k))
    (distinct : k = 10 ∨ k = 12 → ¬ Isomorphic b a n)
    (project : ∀ g, Eligible g n (2*k) → ∃ D : Matched, D.Optimal k ∧ Projects g n k D)
    (limit : ∀ D E H : Matched, D.Optimal k → E.Optimal k → H.Optimal k →
      D.Iso E ∨ ((k = 10 ∨ k = 12) ∧ (D.Iso H ∨ H.Iso E))) : Bijection n k := by
  obtain ⟨A,oa,pa⟩ := project _ ga
  obtain ⟨B,ob,pb⟩ := project _ gb
  have cover (D : Matched) (d : D.Optimal k) : D.Iso A ∨ ((k = 10 ∨ k = 12) ∧ D.Iso B) := by
    rcases limit D A B d oa ob with l | ⟨t,r | diff⟩
    · exact .inl l
    · exact .inr ⟨t,r⟩
    · exact False.elim (distinct t (pb.lift pa diff))
  refine ⟨project,?_,?_⟩
  · intro D d
    rcases cover _ d with l | ⟨_,r⟩
    · exact ⟨_,ga,pa.change l⟩
    · exact ⟨_,gb,pb.change r⟩
  intro g h D E gg gh d e pg ph
  refine ⟨?_,pg.lift ph⟩
  intro iso
  rcases cover _ d with l | ⟨t,r⟩ <;> rcases cover _ e with w | ⟨z,u⟩
  · exact l.trans (w.symm oa.1.unique)
  · exact False.elim (distinct z (((pb.lift ph (u.symm ob.1.unique)).trans
      (iso.symm gg.simple)).trans (pg.lift pa l)))
  · exact False.elim (distinct t (((pb.lift pg (r.symm ob.1.unique)).trans iso).trans (ph.lift pa w)))
  · exact r.trans (u.symm ob.1.unique)

end Matched
end GirthFourteen
