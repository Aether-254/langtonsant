import PocketBlock
import StripFiveSupport

/-!
# A bound on the full vertical span of upper-side queries

A paid row is charged only once, however many times it is visited.
No query on the initial row or below the opening needs to be counted.
-/

namespace LangtonsAnt.Mouth.Pocket

variable {X Y : Int} {s : State} {n W : Nat} {rows : List Int}

/-- On the upper side, list rows where an initially black cell or
an exterior cell is queried. The initial row can be omitted. -/
def Cover (X Y : Int) (W : Nat) (s : State) (n : Nat) (rows : List Int) : Prop :=
  ∀ i, i<n → Y≤(run s i).pos.2 → (run s i).pos.2≠s.pos.2 →
    paid X W s i → (run s i).pos.2∈rows

private theorem toll {f : Nat → Int} {g : Nat → Prop} (n : Nat)
    (h : ∀ z, f 0<z → z+12≤f n → ∃ t, t<n ∧ z≤f t ∧ f t<z+12 ∧ g t)
    {B : Int} (hb : f 0<B) (q : List Int)
    (hc : ∀ t, t<n → B≤f t → f t<f n → g t → f t∈q) :
    f n < B+12*(q.length:Int)+12 := by
  suffices ∀ m : Nat, q.length≤m → f n < B+12*(m:Int)+12 from this _ (Nat.le_refl _)
  intro m hm
  induction m generalizing B q with
  | zero =>
    by_cases he : B+12≤f n
    · obtain ⟨t,ht,hl,hr,hg⟩ := h B hb he
      have := hc t ht hl (by omega) hg
      rw [List.length_eq_zero_iff.mp (by omega : q.length=0)] at this
      contradiction
    omega
  | succ m ih =>
    by_cases he : B+12≤f n
    · obtain ⟨t,ht,hl,hr,hg⟩ := h B hb he
      have hi := hc t ht hl (by omega) hg
      have hm' : (q.erase (f t)).length≤m := by rw [List.length_erase_of_mem hi]; omega
      have := ih (B:=B+12) (by omega) (q.erase (f t)) (by
        intro j hj hx hy hp
        apply (List.mem_erase_of_ne (by omega : f j≠f t)).mpr
        exact hc j hj (by omega) hy hp) hm'
      omega
    omega

theorem height (hw : W≤9) (hc : Cover X Y W s n rows)
    (hb : s.pos.2<Y) :
    ∀ i, i≤n → (run s i).pos.2<Y+↑(12*rows.length+12) := by
  intro i hi
  have h := toll (f:=fun t => (run s t).pos.2) (g:=paid X W s) i
    (fun _ hl hr => north hw hl hr X) hb rows (by
      intro j hj hl _ hg
      exact hc j (by omega) hl (by omega) hg)
  omega

theorem spread (hw : W≤9) (hc : Cover X Y W s n rows) :
    ∃ B : Int, Y≤B ∧ ∀ i, i≤n → Y≤(run s i).pos.2 →
      B≤(run s i).pos.2 ∧ (run s i).pos.2<B+↑(12*rows.length+25) := by
  by_cases hb : s.pos.2<Y
  · refine ⟨Y,Int.le_refl _,?_⟩
    intro i hi hy
    have := height hw hc hb i hi
    omega
  let up := rows.filter fun z => decide (s.pos.2+1≤z)
  let down := (rows.map Neg.neg).filter fun z => decide (1-s.pos.2≤z)
  have hn : up.length+down.length≤rows.length :=
    StripFive.Support.count_split s.pos.2 rows
  let B := max Y (s.pos.2-12*↑down.length-12)
  refine ⟨B,by unfold B; omega,?_⟩
  intro i hi hy
  have hu := toll (f:=fun t => (run s t).pos.2) (g:=paid X W s) i
    (fun _ hl hr => north hw hl hr X) (B:=s.pos.2+1) (by simp; omega) up (by
      intro j hj hl _ hg
      exact List.mem_filter.mpr ⟨hc j (by omega) (by omega) (by omega) hg,
        decide_eq_true hl⟩)
  have hd := toll (f:=fun t => -(run s t).pos.2) (g:=paid X W s) i
    (fun _ hl hr => south hw hl hr X) (B:=1-s.pos.2) (by simp; omega) down (by
      intro j hj hl hr hg
      have hm := hc j (by omega) (by omega) (by omega) hg
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true hl⟩)
  unfold B
  omega

end LangtonsAnt.Mouth.Pocket
