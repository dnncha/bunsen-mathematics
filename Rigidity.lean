import Graph

namespace GirthFourteen

theorem exhaust {a b : List Nat} (ha : a.Nodup) (hs : a ⊆ b)
    (hl : b.length ≤ a.length) : a.Perm b := by
  induction a generalizing b with
  | nil => simp at hl; simp [hl]
  | cons x a ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp ha
    have h : x ∈ b := hs (by simp)
    have sub : a ⊆ b.erase x := by
      intro y hy
      exact (List.mem_erase_of_ne (show y ≠ x from fun e => hx (e ▸ hy))).mpr
        (hs (by simp [hy]))
    have l := List.length_erase_of_mem h
    exact (List.Perm.cons x (ih hd sub (by simp at hl; omega))).trans
      (List.perm_cons_erase h).symm

def forced (g : Graph) (n x u : Nat) : Bool :=
  (g x).any fun y => decide (y < n) && (g y == [u,x] || g y == [x,u])

theorem force_mem {g : Graph} {n x u : Nat} {s : List Nat}
    (hs : Dominates g n s) (h : forced g n x u = true) (hx : x ∉ s) : u ∈ s := by
  simp only [forced, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨y, _, hy, e⟩ := h
  obtain ⟨z, hz, hz'⟩ := hs.2.2 y hy
  rcases e with e | e <;> simp [e] at hz <;> rcases hz with rfl | rfl <;> simp_all

def checkPrivate (g : Graph) (n r : Nat) (u v : Nat → Nat) : Bool :=
  (List.range r).all fun x =>
    forced g n x (u x) && forced g n x (v x) && decide (r ≤ u x) &&
    decide (r ≤ v x) && (List.range r).all fun y =>
      (v x != u y) && (x == y || u x != u y)

def UniqueSet (g : Graph) (n r : Nat) : Prop :=
  ∀ s, Dominates g n s → s.length ≤ r → s.Perm (List.range r)

theorem private_sound {g : Graph} {n r : Nat} {u v : Nat → Nat}
    (h : checkPrivate g n r u v = true) : UniqueSet g n r := by
  simp only [checkPrivate, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  intro s hs hl
  let f := fun x => if x ∈ s then x else u x
  have sub : (List.range r).map f ⊆ s := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    dsimp [f]
    split
    · assumption
    · exact force_mem hs (h x (List.mem_range.mp hx)).1.1.1.1 (by assumption)
  have nodup : ((List.range r).map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range r)
    intro x y hx hy ne
    have a := List.mem_range.mp hx
    have b := List.mem_range.mp hy
    have ux := (h x a).1.1.2
    have uy := (h y b).1.1.2
    have diff := ((h x a).2 y b).2.resolve_left ne
    change f x ≠ f y
    dsimp [f]
    split <;> split <;> omega
  have perm := exhaust nodup sub (by simpa using hl)
  apply List.Perm.symm
  refine exhaust (List.nodup_range _) ?_ (by simpa using hl)
  intro x hx
  have a := h x (List.mem_range.mp hx)
  by_cases e : x ∈ s
  · exact e
  have hv := force_mem hs a.1.1.1.2 e
  obtain ⟨y, hy, he⟩ := List.mem_map.mp (perm.mem_iff.mpr hv)
  have b := List.mem_range.mp hy
  have ne := (a.2 y b).1
  have le := a.1.2
  dsimp [f] at he
  split at he <;> omega

def Isomorphic (g h : Graph) (n : Nat) : Prop :=
  ∃ f : Nat → Nat, ((List.range n).map f).Perm (List.range n) ∧
    ∀ x < n, ((g x).map f).Perm (h (f x))

def mixedEdge (g : Graph) (n : Nat) : Bool :=
  (List.range n).any fun x => (g x).length == 4 &&
    (g x).any fun y => decide (y < n) && (g y).length == 3

theorem mixed_preserved {g h : Graph} {n : Nat} (iso : Isomorphic g h n)
    (e : mixedEdge g n = true) : mixedEdge h n = true := by
  obtain ⟨f, hf, he⟩ := iso
  simp only [mixedEdge, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at e ⊢
  obtain ⟨x,hx,dx,y,hy,ly,dy⟩ := e
  have bound : ∀ i < n, f i < n := fun i hi =>
    List.mem_range.mp (hf.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  exact ⟨f x, bound x hx, by rw [← (he x hx).length_eq,List.length_map,dx],
    f y, (he x hx).mem_iff.mp (List.mem_map.mpr ⟨y,hy,rfl⟩), bound y ly,
    by rw [← (he y ly).length_eq,List.length_map,dy]⟩

end GirthFourteen
