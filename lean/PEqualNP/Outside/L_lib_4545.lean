import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4545 : (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro bit InHull hull rel
  have hrel : rel = ∅ := by
    ext p
    simp [rel]
  rw [hrel]
  symm
  refine Finset.eq_empty_of_forall_notMem (fun x hx => ?_)
  obtain ⟨_, c, h0, _⟩ :=
    (@Finset.mem_filter _ (fun x => InHull 4 ∅ x) (fun x => Classical.propDecidable _) _ _).mp hx
  rw [Finset.sum_empty] at h0
  exact absurd h0 (by decide)
