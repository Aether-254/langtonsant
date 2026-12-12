import FreshCompact

/-!
At the record phase supplied by RecordPair, normalizing the incoming
heading fixes the diagonal orientation, not merely the first six reads.
Everything strictly beyond the record line starts white.
-/

namespace LangtonsAnt.DiagonalStrip.Fresh.Search
open RootWord

theorem all_heights {W p : Nat} {w : Nat → Bool} (h : RootBounds W p w) :
    ∃ a : Bool, transverse a (wordDrift p w) = 0 ∧
      ∀ i j, transverse a (wordPos w i) - transverse a (wordPos w j) ≤ (W:Int) := by
  obtain ⟨a,ha,hb⟩ := h.shape
  have he (n : Nat) : transverse a (wordPos w n) = transverse a (wordPos w (n%p)) := by
    have hpos := repeatWord_position h.consistent.1 n
    rw [h.least.2.1.repeat_eq] at hpos
    rw [hpos]
    cases a
    · simp only [transverse,Bool.false_eq_true,ite_false] at ha ⊢
      have hh : (wordDrift p w).1 = (wordDrift p w).2 := by omega
      simp only [addPoint,scalePoint,hh]
      omega
    · simp only [transverse,ite_true] at ha ⊢
      have hh : (wordDrift p w).2 = -(wordDrift p w).1 := by omega
      simp only [addPoint,scalePoint,hh,Int.mul_neg]
      omega
  refine ⟨a,ha,fun i j => ?_⟩
  rw [he i,he j]
  exact hb _ (Nat.mod_lt _ h.least.1) _ (Nat.mod_lt _ h.least.1)

theorem shifted_least {p : Nat} {w : Nat → Bool}
    (hp : LeastReadPeriod p w) (m : Nat) :
    LeastReadPeriod p (fun n => w (m+n)) := by
  refine ⟨hp.1,?_,?_⟩
  · intro i
    exact (congrArg w (Nat.add_assoc m i p).symm).trans (hp.2.1 _)
  · intro q hq hr
    apply RootTail.eventual_period_bounds_least (N := m) hp hq
    intro i hi
    have he := hr (i-m)
    simp only [← Nat.add_assoc,show m+(i-m)=i by omega] at he
    exact he

theorem frame (r : Direction) (v : Point)
    (hd : v.2.natAbs = v.1.natAbs)
    (hp : 2 ≤ v.1.natAbs)
    (g : gain (sgnOne v.1) (sgnOne v.2) r = 1)
    (g' : gain (sgnOne v.1) (sgnOne v.2) r.left = 1) :
    rotatePoint (inverseRotation r) v = (-(v.1.natAbs : Int),(v.1.natAbs : Int)) ∧
    ∀ q, linearForm (sgnOne v.1) (sgnOne v.2) (rotatePoint r q) = q.2-q.1 := by
  have h1 := sgnOne_unit v.1
  have h2 := sgnOne_unit v.2
  constructor
  · rcases v with ⟨x,y⟩
    cases r <;> simp only [Direction.left,gain,sgnOne,rotatePoint,inverseRotation,
      Prod.mk.injEq] at g g' ⊢ <;> split at g <;> split at g' <;> omega
  · intro q
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
      cases r <;> simp only [gain,Direction.left,linearForm,rotatePoint,h1,h2,Int.one_mul,
        Int.neg_mul] at g g' ⊢ <;> omega

theorem oriented_strip {a : Bool} {v : Point} {r : Direction} {d : Nat}
    (hp : 2 ≤ d) (hd : rotatePoint (inverseRotation r) v = (-(d:Int),(d:Int)))
    (ha : transverse a v = 0) (q p p' : Point) :
    let lhs := weight (rotatePoint (inverseRotation r) (addPoint (negPoint q) p)) -
      weight (rotatePoint (inverseRotation r) (addPoint (negPoint q) p'))
    lhs = transverse a p - transverse a p' ∨ lhs = transverse a p' - transverse a p := by
  rcases v with ⟨x,y⟩
  cases a <;> cases r <;>
    simp only [transverse,Bool.false_eq_true,ite_false,ite_true,rotatePoint,inverseRotation,
      weight,negPoint,addPoint,Prod.mk.injEq] at hd ha ⊢ <;> omega

theorem normalized_white {m : Nat} {w : Nat → Bool} {a b : Int}
    (hrec : IsRecord a b w (m+1))
    (hrel : ∀ q, linearForm a b (rotatePoint (wordTrace w m).2 q) = q.2-q.1)
    (hgain : gain a b (wordTrace w (m+1)).2 = 1) :
    ∀ q : Point, q.1 < q.2 →
    (normalize (wordTrace w m).2 (wordPos w m) (prescribedState w m)).board q = false := by
  intro q hq
  let d := (wordTrace w m).2
  let p := wordPos w m
  have he : inverseRotation (inverseRotation d) = d := by cases d <;> rfl
  change prescribedBoard w m (subPoint (rotatePoint (inverseRotation (inverseRotation d)) q)
    (negPoint p)) = false
  rw [he,show subPoint (rotatePoint d q) (negPoint p) = addPoint p (rotatePoint d q) by
    apply Prod.ext <;> simp only [subPoint,negPoint,addPoint] <;> omega]
  cases hc : prescribedBoard w m (addPoint p (rotatePoint d q)) with
  | false => rfl
  | true =>
    obtain ⟨i,hi,hpos⟩ := List.mem_map.mp (prescribedBoard_support _ _ _ hc)
    have hh := hrec i (by have := List.mem_range.mp hi; omega)
    have hstep : wordPos w (m+1) = move (wordPos w m) (wordTrace w (m+1)).2 := rfl
    rw [hpos,hstep,addPoint,linearForm_add,linearForm_move_gain,hgain] at hh
    have he' : linearForm a b (rotatePoint d q) = q.2-q.1 := hrel q
    dsimp only [p] at hh
    omega

#print axioms normalized_white
end LangtonsAnt.DiagonalStrip.Fresh.Search
