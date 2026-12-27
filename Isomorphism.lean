import Transport

namespace GirthFourteen

theorem byNeighbors {g h : Graph} {n : Nat} (a : Simple g n) (b : Simple h n)
    (u : Nat → Nat) (ok : ∀ x < n, u x < n)
    (inj : ∀ x < n, ∀ y < n, u x = u y → x = y)
    (edges : ∀ x < n, ∀ y < n, y ∈ g x ↔ u y ∈ h (u x)) : Isomorphic g h n := by
  have pm : ((List.range n).map u).Perm (List.range n) := by
    refine exhaust (distinctMap (List.nodup_range _) (by simpa using inj)) ?_ (by simp)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (ok _ (List.mem_range.mp hx))
  refine ⟨u,pm,?_⟩
  intro x hx
  have sub : (g x).map u ⊆ h (u x) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (edges _ hx _ ((a x hx).2 z hz).1).mp hz
  have back : h (u x) ⊆ (g x).map u := by
    intro y hy
    have vy := ((b _ (ok x hx)).2 _ hy).1
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (pm.symm.subset (List.mem_range.mpr vy))
    exact List.mem_map.mpr ⟨z,(edges x hx z (List.mem_range.mp hz)).mpr hy,rfl⟩
  obtain ⟨l,p⟩ := front back (b _ (ok x hx)).1
  have len := p.length_eq
  rw [List.length_append] at len
  exact exhaust (distinctMap (a _ hx).1 (fun _ hi _ hj =>
    inj _ ((a _ hx).2 _ hi).1 _ ((a _ hx).2 _ hj).1)) sub (by omega)

namespace Packing

variable {g h : Graph} {n : Nat} {s t : List Nat} {c d : Nat → Nat} {p q : List Nat}
  {F : Packing g n s c p []} {G : Packing h n t d q []}
  {f u : Nat → Nat} {v : Nat → Bool}

structure Action (F : Packing g n s c p []) (G : Packing h n t d q [])
    (f u : Nat → Nat) (v : Nat → Bool) : Prop where
  full : F.Exhausts
  all : G.Exhausts
  iso : Relabel F.edge F.mark G.edge G.mark p q f v
  moves : ∀ x < n, F.Corresponds G f v x (u x)

namespace Action
variable (A : Action F G f u v)

include A

theorem roots {x y : Nat} (hx : x < n) (hy : y < n) :
    G.root (u x) = G.root (u y) ↔ F.root x = F.root y := by
  rw [(A.moves _ hx).center,(A.moves _ hy).center]
  have nd : q.Nodup := by simpa using G.sets.unique
  exact ⟨mapUnique (A.iso.perm.symm.nodup nd) (F.rootMem hx) (F.rootMem hy),congrArg f⟩

theorem anchors {x : Nat} (hx : x < n) : u (F.anchor x) = G.anchor (u x) := by
  have sel := F.selected x hx
  have vx := List.mem_range.mp (F.dom.2.1 sel)
  have a := A.moves x hx
  have b := A.moves _ vx
  have mem := b.side.mp sel
  have rt : F.root (F.anchor x) = F.root x := by rw [root,F.fixed _ sel]; rfl
  have eq := (A.roots vx hx).mpr rt
  have side := b.label
  rw [eq,rt,F.fixed _ sel,G.fixed _ mem,← a.label] at side
  rw [root,G.fixed _ mem] at eq
  apply G.sameEndpoint mem (G.selected _ a.bound) eq
  rw [eq]
  exact side

theorem partners {x z : Nat} (l : F.Link x z) : G.Link (u x) (u z) := by
  obtain ⟨w,link,eq⟩ := (A.moves x l.1).partner z l
  obtain ⟨y,rev,eq'⟩ := (A.moves z (F.linkSym l).1).partner x (F.linkSym l)
  have pair := G.unique link (G.linkSym rev) ((A.moves _ l.1).center.trans eq'.symm)
    (eq.trans (A.moves _ (F.linkSym l).1).center.symm)
  exact pair.2 ▸ link

theorem injective (x : Nat) (hx : x < n) (y : Nat) (hy : y < n) (eq : u x = u y) : x = y := by
  have rt := (A.roots hx hy).mp (congrArg G.root eq)
  by_cases sel : x ∈ s
  · have sy := (A.moves _ hy).side.mpr (eq ▸ (A.moves _ hx).side.mp sel)
    have lab := (A.moves _ hx).label
    rw [eq,(A.moves _ hy).label,rt] at lab
    have cancel : ∀ a b c : Bool, (a != c) = (b != c) → b = a := by decide
    have same := cancel _ _ _ lab
    rw [← rt] at same
    simp only [root,F.fixed x sel,F.fixed y sy] at rt same
    exact F.sameEndpoint sel sy rt (by rw [← rt]; exact same)
  · have no : y ∉ s := fun h => sel ((A.moves _ hx).side.mpr (eq.symm ▸ (A.moves _ hy).side.mp h))
    obtain ⟨a,la⟩ := F.outside hx sel
    obtain ⟨b,lb⟩ := F.outside hy no
    have l := A.partners la
    rw [eq] at l
    have other := G.exclusive A.all l (A.partners lb)
    exact (F.unique la lb rt ((A.roots (F.linkSym la).1 (F.linkSym lb).1).mp
      (congrArg G.root other))).1

theorem outsideAdj {x y : Nat} (hx : x < n) (hy : y < n) (no : x ∉ s) :
    y ∈ g x ↔ u y ∈ h (u x) := by
  obtain ⟨z,l⟩ := F.outside hx no
  rw [(F.interior A.full l).mem_iff,(G.interior A.all (A.partners l)).mem_iff,← A.anchors hx]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact or_congr ⟨congrArg u,A.injective _ hy _ (List.mem_range.mp (F.dom.2.1 (F.selected _ hx)))⟩
    ⟨congrArg u,A.injective _ hy _ (F.linkSym l).1⟩

theorem isomorphic : Isomorphic g h n := by
  refine byNeighbors F.simple G.simple u (fun _ hx => (A.moves _ hx).bound) A.injective ?_
  intro x hx y hy
  by_cases sx : x ∈ s
  · by_cases sy : y ∈ s
    · have tx := (A.moves _ hx).side.mp sx
      have ty := (A.moves _ hy).side.mp sy
      have rt := A.roots hx hy
      simp only [root,F.fixed _ sx,F.fixed _ sy,G.fixed _ tx,G.fixed _ ty] at rt
      rw [F.selectedAdj A.full sx sy,G.selectedAdj A.all tx ty,rt]
      exact and_congr_left' (not_congr ⟨congrArg u,A.injective _ hx _ hy⟩)
    · have symm (k : Graph) (a : Simple k n) (x y : Nat) (l : x < n) (w : y < n) :
          y ∈ k x ↔ x ∈ k y := ⟨fun e => ((a _ l).2 _ e).2.2,fun e => ((a _ w).2 _ e).2.2⟩
      rw [symm g F.simple x y hx hy,symm h G.simple _ _ (A.moves _ hx).bound (A.moves _ hy).bound]
      exact A.outsideAdj hy hx sy
  · exact A.outsideAdj hx hy sx

end Action

theorem liftRelabel (full : F.Exhausts) (all : G.Exhausts)
    (iso : Relabel F.edge F.mark G.edge G.mark p q f v) : Isomorphic g h n := by
  obtain ⟨u,hu⟩ := F.transport G full all iso
  exact Action.isomorphic (show Action F G f u v from ⟨full,all,iso,hu⟩)

#print axioms liftRelabel

end Packing
end GirthFourteen
