import QuietPairSlots

/-!
# Original endpoint masks affordable at both ends

On an odd-visit site either initial mark costs one unit in total:
its endpoint bits differ. An even-visit site costs zero if not
marked, two otherwise. These are changes relative to time zero,
not black cells or read colors.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair
open HueMarks (Word)

def labels : Word → Nat → List Word
  | [],_ => [[]]
  | true::p,k =>
    if k=0 then [] else
      let xs := labels p (k-1)
      xs.map (false :: ·) ++ xs.map (true :: ·)
  | false::p,k =>
    (labels p k).map (false :: ·) ++
      (if k<2 then [] else (labels p (k-2)).map (true :: ·))

theorem select {x b : Bool} {u : Word} {D : List Word} :
    b::u∈D.map (x :: ·) ↔ b=x ∧ u∈D := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := List.mem_map.mp h
    cases he
    exact ⟨rfl,hv⟩
  rintro ⟨rfl,hu⟩
  exact List.mem_map_of_mem hu

theorem merge (u p : Word) (b x : Bool) :
    combine (b::u) (x::p)=(b ^^ x)::combine u p := rfl

theorem admissible (p u : Word) (k : Nat) :
    u∈labels p k ↔ u.length=p.length ∧ u.count true+(combine u p).count true≤k := by
  induction p generalizing u k with
  | nil => cases u <;> simp [labels,combine]
  | cons x p ih =>
    cases u with
    | nil =>
      cases x <;> rw [labels] <;> split <;> simp
    | cons b u =>
      rw [merge,List.count_cons,List.count_cons]
      cases x <;> rw [labels] <;> split <;> cases b <;>
        simp only [List.mem_append,select,ih,List.length_cons] <;> simp <;> omega

end LangtonsAnt.BlackCountBound.Sluice.HuePair
