import StaircaseWalk

/-!
# Exact queried initial ink of a staircase receipt

The receipt constrains only the 2r queried sites.
Its active ink consists exactly of the intermediate
diagonal points, with no use of total finite support.
-/
namespace LangtonsAnt.Foreland.Staircase
open Plimsoll Capstan Mooring
set_option maxHeartbeats 800000
variable {s : State} {r n j k : Nat} {p : Point}

theorem march (w : s.dir=.north) (t : Receipt s r ∨ Finish s r) (q : k≤r) :
    Frame s k := by
  induction k with
  | zero => simp [Frame,atEven,w]
  | succ k ih =>
    apply (advance (r:=r) (ih (by omega)) ?_).2.2
    rcases t with g|g
    · exact .inl (g.2 k q)
    exact .inr ⟨g,q⟩

theorem Receipt.finish (w : Receipt s r) : Finish s r :=
  (march w.1 (.inl w) (Nat.le_refl _)).1

theorem Finish.receipt (h : Finish s r) (v : (active s (2*r)).length≤r-1)
    (e : 0<r) : Receipt s r := by
  have w := h.launch v e
  exact ⟨w,fun k q => (advance (march w (.inr h) (Nat.le_of_lt q)) (.inr ⟨h,q⟩)).1⟩

theorem Receipt.even (w : Receipt s r) (q : k≤r) : Frame s k :=
  march w.1 (.inl w) q

theorem Receipt.odd (w : Receipt s r) (q : k<r) : OddFrame s k :=
  to_odd (w.even (Nat.le_of_lt q)) (w.2 k q).1

theorem Receipt.active_iff (w : Receipt s r) :
    p∈active s (2*r) ↔ ∃ k, 0<k ∧ k<r ∧ p=atEven s.pos k := by
  rw [Plimsoll.active_iff]
  constructor
  · rintro ⟨⟨n,e,rfl⟩,z⟩
    let k := n/2
    have q : k<r := by unfold k;omega
    have y := w.2 k q
    by_cases m : n=2*k
    · rw [m,(w.even (Nat.le_of_lt q)).1,y.1] at z
      have a := of_decide_eq_true z
      exact ⟨k,by omega,q,by rw [m,(w.even (Nat.le_of_lt q)).1]⟩
    have f : n=2*k+1 := by unfold k at m ⊢;omega
    rw [f,(w.odd q).1,y.2] at z
    contradiction
  rintro ⟨k,d,q,rfl⟩
  exact ⟨⟨2*k,by omega,(w.even (Nat.le_of_lt q)).1⟩,
    (w.2 k q).1.trans (decide_eq_true (by omega))⟩

def marks (p : Point) (r : Nat) :=
  (List.range (r-1)).map (fun k => atEven p (k+1))

theorem marks_iff {o : Point} :
    p∈marks o r ↔ ∃ k, 0<k ∧ k<r ∧ p=atEven o k := by
  simp only [marks,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,y,z⟩
    exact ⟨i+1,by omega,by omega,z.symm⟩
  rintro ⟨k,d,q,rfl⟩
  exact ⟨k-1,by omega,by rw [Nat.sub_add_cancel d]⟩

theorem marks_length (o : Point) (r : Nat) : (marks o r).length=r-1 := by
  simp [marks]

theorem Receipt.budget (w : Receipt s r) : (active s (2*r)).length=r-1 := by
  have v : active s (2*r) ⊆ marks s.pos r := fun _ h => marks_iff.mpr (w.active_iff.mp h)
  have g := (simple s _).1.length_le_of_subset v
  rw [marks_length] at g
  exact w.finish.tight g

theorem receipt_iff (e : 0<r) :
    Receipt s r ↔ Finish s r ∧ (active s (2*r)).length≤r-1 :=
  ⟨fun g => ⟨g.finish,Nat.le_of_eq g.budget⟩,fun ⟨h,v⟩ => h.receipt v e⟩

#print axioms march
#print axioms Receipt.finish
#print axioms Finish.receipt
#print axioms Receipt.even
#print axioms Receipt.odd
#print axioms Receipt.active_iff
#print axioms marks_iff
#print axioms marks_length
#print axioms Receipt.budget
#print axioms receipt_iff
end LangtonsAnt.Foreland.Staircase
