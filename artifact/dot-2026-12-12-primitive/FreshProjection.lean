import FreshRoot

/-! A primitive word can be chosen starting at the forced record factor
100001. These six bits are not guessed by the finite classifier. -/
namespace LangtonsAnt.DiagonalStrip.Fresh
open RootWord

def front : List Bool := [true,false,false,false,false,true]

theorem start_front {q : Nat} {w : Nat → Bool}
    (hq : 0 < q) (hr : ReadPeriod q w) (hc : ConsistentWord q w) :
    ∃ i, prefixBits 6 (fun j => w (i+j)) = front := by
  obtain ⟨i,_,h0,h1,h2,h3,h4,h5⟩ := hc.front_factor hq
  rw [hr.mod_eq] at h1 h2 h3 h4 h5
  refine ⟨i,?_⟩
  change [w i,w (i+1),w (i+2),w (i+3),w (i+4),w (i+5)] = front
  rw [h0,h1,h2,h3,h4,h5,front]

theorem prefix_front {w : Nat → Bool} {p : Nat} (hp : 6 ≤ p)
    (h : prefixBits 6 w = front) :
    ∃ tail : List Bool, prefixBits p w = front ++ tail ∧ tail.length = p-6 := by
  have ht : (prefixBits p w).take 6 = front := by
    rw [prefixBits, ← List.map_take, List.take_range, Nat.min_eq_left hp]
    exact h
  refine ⟨(prefixBits p w).drop 6,?_,?_⟩
  · rw [← ht,List.take_append_drop]
  · rw [List.length_drop,prefix_length]

def searchCap (W : Nat) := min (periodCap W) (periodLimit W)

private theorem push_reads {s : State} {T p t : Nat} (ht : T ≤ t)
    (hr : ∀ j, readColor s (T+j+p) = readColor s (T+j)) :
    ReadPeriod p (fun i => readColor s (t+i)) := by
  intro i
  have he := hr (t+i-T)
  rw [show T+(t+i-T) = t+i by omega,Nat.add_assoc] at he
  exact he

/-- Every sum-axis strip tail yields a least-period word, in a fixed
six-bit phase, obeying the new bounds and the earlier length bound. -/
theorem project_sum {s : State} {W S : Nat} {B : Int}
    (hf : FiniteSupport s.board)
    (hs : ∀ n, S ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    ∃ t p : Nat, S ≤ t ∧ p ≤ searchCap W ∧
      prefixBits 6 (fun i => readColor s (t+i)) = front ∧
      RootBounds W p (fun i => readColor s (t+i)) := by
  obtain ⟨u,q,m,hq,_,hm,hsize,hcap,hh,hr⟩ := effective_bounds s B W S hf hs
  obtain ⟨v,Q,_,hQ,_,_,hlimit,_,hr'⟩ := eventual_strip_effective_bounds s B W S hf hs
  let k := S+u+v
  have ha : HighwayFrom s k q (m,-m) := fun n hn => hh n (by unfold k at hn; omega)
  obtain ⟨i,hfront⟩ := start_front hq (push_reads (t := k) (by unfold k; omega) hr)
    (periodic_tail_consistent_at_start hf hq ha)
  let t := k+i
  let w := fun j => readColor s (t+j)
  have ht : S ≤ t := by unfold t k; omega
  have ha' : HighwayFrom s t q (m,-m) := fun n hn => ha n (by unfold t at hn; omega)
  have hw : ReadPeriod q w := push_reads (by unfold t k; omega) hr
  have hw' : ReadPeriod Q w := push_reads (by unfold t k; omega) hr'
  obtain ⟨p,hp⟩ := exists_least_read_period hq hw
  refine ⟨t,p,ht,Nat.le_min.mpr
    ⟨Nat.le_trans (hp.2.2 q hq hw) hcap,Nat.le_trans (hp.2.2 Q hQ hw') hlimit⟩,?_,?_⟩
  · simpa only [t,Nat.add_assoc] using hfront
  · have hd : magnitude q w = m.natAbs := drift_size ha' (fun _ => rfl)
    exact root_bounds (periodic_tail_consistent_at_start hf hq ha') hq hw
      (shape_cut hq hw ha' (fun _ => rfl) (fun j => hs (t+j) (by omega)))
      (by rw [hd]; exact hm) (by rw [hd]; exact hsize) hp

theorem project {s : State} {W : Nat}
    (hf : FiniteSupport s.board) (hs : CapturedAtWidth W s) :
    ∃ t p : Nat, p ≤ searchCap W ∧
      prefixBits 6 (fun i => readColor s (t+i)) = front ∧
      RootBounds W p (fun i => readColor s (t+i)) := by
  obtain ⟨a,B,S,hs⟩ := hs
  have hrotate : ∃ r : Direction, ∀ n, S ≤ n →
      B ≤ weight (run (rotateState r s) n).pos ∧ weight (run (rotateState r s) n).pos ≤ B+W := by
    cases a
    · refine ⟨.west,fun n hn => ?_⟩
      rw [rotate_run]
      have hh := hs n hn
      simp only [transverse, Bool.false_eq_true, ite_false] at hh
      change B ≤ -(run s n).pos.2 + (run s n).pos.1 ∧
        -(run s n).pos.2 + (run s n).pos.1 ≤ B+W
      omega
    · refine ⟨.north,fun n hn => ?_⟩
      rw [rotate_run]
      exact hs n hn
  obtain ⟨r,hr⟩ := hrotate
  obtain ⟨t,p,_,hc,hfront,hroot⟩ := project_sum (finiteSupport_rotate hf r) hr
  refine ⟨t,p,hc,?_,?_⟩
  · simpa only [rotate_readColor] using hfront
  · simpa only [rotate_readColor] using hroot

theorem searchCap_ten : searchCap 10 = 69560924271481843200 := by
  rw [searchCap,periodCap_ten,span_ten_period_explicit]
  apply Nat.min_eq_left
  have hmono (k : Nat) : signatureCount 11 k ≤ signatureCount 11 (k+1) := by
    rw [signatureCount]
    omega
  have hall (j d : Nat) : signatureCount 11 j ≤ signatureCount 11 (j+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans ih (hmono _)
  have hlow : 69560924271481843200 ≤ signatureCount 11 16 * 6813 := by decide +kernel
  exact Nat.le_trans hlow (Nat.mul_le_mul_right _ (hall 16 2162))

#print axioms project_sum
#print axioms project
#print axioms searchCap_ten
end LangtonsAnt.DiagonalStrip.Fresh
