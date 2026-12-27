import Lifts
import Rigidity

namespace GirthFourteen

theorem pack {g : Graph} {n r : Nat} {s : List Nat} (h : Eligible g n r)
    (dom : Dominates g n s) :
    ∃ c p b, Nonempty (Packing g n s c p b) := by
  obtain ⟨c,star⟩ := starCover h.simple dom
  obtain ⟨p,b,sets⟩ := census star dom.1
  have choose : ∀ i, ∃ z, (i ∈ s → z = i) ∧ (i < n → z ∈ s) ∧
      (i < n → i ∉ s → z ∈ g i) := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨i,fun _ => rfl,fun _ => hi,fun _ no => False.elim (no hi)⟩
    by_cases le : i < n
    · obtain ⟨z,e,hz⟩ := dom.2.2 i le
      exact ⟨z,fun a => False.elim (hi a),fun _ => hz,fun _ _ => e⟩
    exact ⟨i,fun _ => rfl,fun l => False.elim (le l),fun l => False.elim (le l)⟩
  obtain ⟨a,ha⟩ := Classical.skolem.mp choose
  exact ⟨c,p,b,⟨⟨h.simple,h.girth,h.degree,dom,star,sets,a,fun i => (ha i).2.1,
    fun i => (ha i).1,fun i => (ha i).2.2⟩⟩⟩

namespace Packing

variable {g : Graph} {n : Nat} {s : List Nat} {c : Nat → Nat} {p b : List Nat}
  (F : Packing g n s c p b)

noncomputable def ends (a d : List Nat) : List Nat :=
  a.flatMap fun i => (d.filter (F.edge i)).map (F.tip i)

theorem countEnds (a d : List Nat) : (F.ends a d).length = arcs F.edge a d := by
  induction a with
  | nil => simp [arcs,ends]
  | cons i t ih => simp [ends] at ih; simp [arcs,ends,ih]

theorem outside {x : Nat} (hx : x < n) (no : x ∉ s) : ∃ y, F.Link x y := by
  have many := F.degree x hx
  have uniq := (F.simple _ hx).1
  have chosen := F.attach x hx no
  have diff : ∃ y ∈ g x, y ≠ F.anchor x := by
    apply Classical.byContradiction
    intro none
    have e : (g x).erase (F.anchor x) = [] := by
      have nmem := uniq.not_mem_erase (a := F.anchor x)
      generalize eq : (g x).erase (F.anchor x) = l at *
      cases l with
      | nil => rfl
      | cons y ys =>
        have mem : y ∈ (g x).erase (F.anchor x) := by simp [eq]
        exact False.elim (none ⟨y,List.erase_subset _ _ mem,fun e => nmem (by simp [e])⟩)
    have len := List.length_erase_of_mem chosen
    rw [e,List.length_nil] at len
    omega
  obtain ⟨y,edge,ne⟩ := diff
  have hy := (F.simple x hx).2 y edge
  refine ⟨y,hx,edge,?_⟩
  rintro ⟨_,_,a | a | a⟩
  · exact ne a.symm
  · exact no (a ▸ F.selected y hy.1)
  · exact no a.1

theorem contains : List.range n ⊆ s ++ F.ends (p++b) (p++b) := by
  intro x hx
  by_cases sel : x ∈ s
  · exact List.mem_append.mpr (.inl sel)
  have le := List.mem_range.mp hx
  obtain ⟨y,h⟩ := F.outside le sel
  have e : F.Joins (F.root x) (F.root y) x y := ⟨h,rfl,rfl⟩
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,F.valid x le,
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨F.valid y (F.linkSym h).1,
    F.edge_iff.mpr ⟨x,y,e⟩⟩,F.tip_eq e⟩⟩))

theorem order : n ≤ s.length + twiceLinks F.edge p b := by
  rw [doubled F.quotient,← F.countEnds,← List.length_append]
  by_cases h : (s ++ F.ends (p++b) (p++b)).length ≤ (List.range n).length
  · have eq := (exhaust (List.nodup_range n) F.contains h).length_eq
    simpa using Nat.le_of_eq eq
  · simp only [List.length_range] at h; omega

theorem exactCover (sharp : s.length + twiceLinks F.edge p b ≤ n) :
    (List.range n).Perm (s ++ F.ends (p++b) (p++b)) := by
  apply exhaust (List.nodup_range _) F.contains
  rw [List.length_range,List.length_append,F.countEnds,← doubled F.quotient]
  exact sharp

end Packing
end GirthFourteen
