import Witnesses
import Parity

namespace GirthFourteen

def dominationCheck (g : Graph) (n : Nat) (s : List Nat) : Bool :=
  decide s.Nodup && s.all (fun i => decide (i < n)) &&
  (List.range n).all (fun i => (g i).any (fun j => s.contains j))

theorem dominationSound {g n s} (ok : dominationCheck g n s = true) : Dominates g n s := by
  simp only [dominationCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.contains_iff, List.mem_range] at ok
  exact ⟨ok.1.1,fun i hi => List.mem_range.mpr (ok.1.2 i hi),ok.2⟩

theorem noPerfect {s : List Nat} (h : Dominates w98mixed 98 s) (sz : s.length ≤ 26) :
    ¬ PerfectOn w98mixed s := by
  have mem (x : Nat) : x ∈ s ↔ x < 26 := (w98mixedUnique s h sz).mem_iff.trans List.mem_range
  rintro ⟨f,hf⟩
  have leaf (i : Nat) (hi : i < 26) (only : ∀ j ∈ w98mixed i, j < 26 → j = 21) :
      f 21 = i := by
    obtain ⟨a,b,c,_⟩ := hf i ((mem i).mpr hi)
    rwa [only _ b ((mem _).mp a)] at c
  have a := leaf 20 (by decide) (by simp [w98mixed,List.getD])
  have b := leaf 22 (by decide) (by simp [w98mixed,List.getD])
  omega

theorem pairedNumber28 :
    (∃ s, Dominates w98mixed 98 s ∧ PerfectOn w98mixed s ∧ s.length = 28) ∧
    ∀ s, Dominates w98mixed 98 s → PerfectOn w98mixed s → 28 ≤ s.length := by
  constructor
  · refine ⟨extended,dominationSound (by decide +kernel),⟨partner,?_⟩,by decide⟩
    have test : extended.all (fun x => extended.contains (partner x) &&
        (w98mixed x).contains (partner x) && partner (partner x) == x && partner x != x) = true := by
      decide +kernel
    simp only [List.all_eq_true,Bool.and_eq_true,List.contains_iff,beq_iff_eq,bne_iff_ne] at test
    intro x hx
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := test x hx
    exact ⟨a,b,c,d⟩
  · intro s hs hp
    obtain ⟨k,eq⟩ := perfectEven hs.1 hp
    have ne : ¬ s.length ≤ 26 := fun h => noPerfect hs h hp
    omega

theorem exception :
    Eligible w98mixed 98 26 ∧ UniqueSet w98mixed 98 26 ∧
    Dominates w98mixed 98 (List.range 26) ∧
    ∀ s, Dominates w98mixed 98 s → s.length ≤ 26 →
      s.length = 26 ∧ ¬ PerfectOn w98mixed s ∧ ¬ Paired w98mixed s := by
  refine ⟨w98mixedOk,w98mixedUnique,dominationSound (by decide +kernel),?_⟩
  intro s h l
  have perm := w98mixedUnique s h l
  refine ⟨by simpa using perm.length_eq,noPerfect h l,?_⟩
  intro hp
  have mem (i : Nat) (hi : i < 26) := perm.mem_iff.mpr (List.mem_range.mpr hi)
  obtain ⟨y,_,_,one⟩ := hp 21 (mem _ (by decide))
  have a := one 20 (mem _ (by decide)) (by decide +kernel)
  have b := one 22 (mem _ (by decide)) (by decide +kernel)
  omega

#print axioms pairedNumber28
#print axioms exception
end GirthFourteen
