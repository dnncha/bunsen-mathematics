import Witnesses
namespace GirthFourteen
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def induced (g : Graph) (r : Nat) :=
  (List.range r).map (fun i => (g i).filter (fun j => decide (j < r)))

def tenPairs : List (List Nat) :=
  [[1],[0],[3],[2],[5],[4],[7],[6],[9],[8],[11],[10],[13],[12],[15],[14],[17],[16],[19],[18]]

def path20 : List (List Nat) := [[21],[20,22],[21]]

theorem structures :
    induced w83 23 = tenPairs ++ path20 ∧
    induced w93 25 = tenPairs ++ path20 ++ [[24],[23]] ∧
    induced w98mixed 26 = tenPairs ++ path20 ++ [[24],[23,25],[24]] ∧
    induced w98pairs 26 = tenPairs ++ [[21],[20],[23],[22],[25],[24]] ∧
    induced w98oddcycle 26 = tenPairs ++ [[21],[20],[23],[22],[25],[24]] := by
  decide +kernel

def ring : List Nat := [12,26,27,0,39,38,14,15,40,41,2,29,28,13]

theorem exactCycle :
    ring.Nodup ∧ ring.length = 14 ∧ ring ⊆ List.range 98 ∧
    ∀ i : Fin 14, ring.getD ((i.val+1)%14) 0 ∈ w98mixed (ring.getD i.val 0) := by
  refine ⟨by decide +kernel,by decide,?_,by decide +kernel⟩
  intro i hi
  simp [ring] at hi
  exact List.mem_range.mpr (by omega)

def joins26 (g : Graph) (i j : Nat) : Bool :=
  [2*i,2*i+1].any fun x => (g x).any fun y =>
    decide (26 ≤ y) && (g y).any fun z =>
      decide (26 ≤ z) && (g z).any fun w => w == 2*j || w == 2*j+1

def TwoColors (g : Graph) : Prop :=
  ∃ f : Fin 13 → Bool, ∀ i j : Fin 13, joins26 g i j = true → f i ≠ f j

theorem distinctQuotients : TwoColors w98pairs ∧ ¬ TwoColors w98oddcycle := by
  constructor
  · exact ⟨fun i => decide (i.val < 6),by decide +kernel⟩
  · rintro ⟨f,h⟩
    have chain : ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
      intro a b c d e
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp
    exact chain _ _ _ _ _ (h 12 10 (by decide +kernel)) (h 10 0 (by decide +kernel))
      (h 0 6 (by decide +kernel)) (h 6 4 (by decide +kernel)) (h 4 12 (by decide +kernel))

#print axioms structures
#print axioms exactCycle
#print axioms distinctQuotients
def threeEdge (g : Graph) (n : Nat) : Bool :=
  (List.range n).any fun x => (g x).length == 3 &&
    (g x).any fun y => decide (y < n) && (g y).length == 3

theorem threePreserved {g h : Graph} {n : Nat} (iso : Isomorphic g h n)
    (e : threeEdge g n = true) : threeEdge h n = true := by
  obtain ⟨f, hf, he⟩ := iso
  simp only [threeEdge, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at e ⊢
  obtain ⟨x,hx,dx,y,hy,ly,dy⟩ := e
  have bound : ∀ i < n, f i < n := fun i hi =>
    List.mem_range.mp (hf.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  exact ⟨f x, bound x hx, by rw [← (he x hx).length_eq,List.length_map,dx],
    f y, (he x hx).mem_iff.mp (List.mem_map.mpr ⟨y,hy,rfl⟩), bound y ly,
    by rw [← (he y ly).length_eq,List.length_map,dy]⟩

theorem distinctGraphs :
    ¬ Isomorphic w98oddcycle w98pairs 98 ∧ ¬ Isomorphic w98oddcycle w98mixed 98 ∧
    ¬ Isomorphic w98pairs w98mixed 98 := by
  have yes : mixedEdge w98oddcycle 98 = true := by decide +kernel
  have no : mixedEdge w98pairs 98 = false := by decide +kernel
  have a : threeEdge w98pairs 98 = true := by decide +kernel
  have b : threeEdge w98oddcycle 98 = true := by decide +kernel
  have c : threeEdge w98mixed 98 = false := by decide +kernel
  exact ⟨fun i => Bool.false_ne_true (no.symm.trans (mixed_preserved i yes)),
    fun i => Bool.false_ne_true (c.symm.trans (threePreserved i b)),
    fun i => Bool.false_ne_true (c.symm.trans (threePreserved i a))⟩

#print axioms distinctGraphs
end GirthFourteen
