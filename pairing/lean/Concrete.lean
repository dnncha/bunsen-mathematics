import Geometry
import Matching

namespace GirthFourteen
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

theorem matchingOnPrefix {g : Graph}
    (ok : ∀ i : Fin 26, ((g i).filter (fun j => decide (j < 26))) =
      [if i.val % 2 = 0 then i.val+1 else i.val-1]) :
    Paired g (List.range 26) := by
  intro i hi
  have h := ok ⟨i,List.mem_range.mp hi⟩
  let t := if i % 2 = 0 then i+1 else i-1
  change (g i).filter (fun j => decide (j < 26)) = [t] at h
  have ht := List.mem_filter.mp (show t ∈ (g i).filter (fun j => decide (j < 26)) by simp [h])
  refine ⟨t,List.mem_range.mpr (of_decide_eq_true ht.2),ht.1,?_⟩
  intro j hj e
  have mem : j ∈ (g i).filter (fun j => decide (j < 26)) :=
    List.mem_filter.mpr ⟨e,decide_eq_true (List.mem_range.mp hj)⟩
  simpa only [h,List.mem_singleton] using mem

theorem pairedWitnesses : Paired w98pairs (List.range 26) ∧ Paired w98oddcycle (List.range 26) :=
  ⟨matchingOnPrefix (by decide +kernel),matchingOnPrefix (by decide +kernel)⟩

def compressedLink (g : Graph) (i j : Nat) : Bool :=
  (g i).any fun x => decide (26 ≤ x) && (g x).any fun y =>
    decide (26 ≤ y) && (g y).contains j

theorem compressionExample : ∀ i j : Fin 13, ∀ u v : Bool,
    compressedLink w98pairs (2*i.val+u.toNat) (2*j.val+v.toNat) =
      (plane.links i j).contains (u,v) := by
  decide +kernel

#print axioms pairedWitnesses
#print axioms compressionExample
end GirthFourteen
