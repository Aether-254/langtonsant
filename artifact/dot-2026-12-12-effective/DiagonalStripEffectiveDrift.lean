import DiagonalCutDriftBound
import DiagonalTwoWallVisits

/-! A fixed width gives a computable drift cap even when the time of strip
capture and the initial black support are completely unbounded. -/

namespace LangtonsAnt.DiagonalStrip
open EastExcursionReplay

theorem words_length_eq {A B : List Int} (h : A.length = B.length) (K : Nat) :
    (words A K).length = (words B K).length := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [words,List.length_cons,List.length_flatMap,List.length_map,List.map_const']
    rw [h, ih]

def driftLimit (W : Nat) : Nat :=
  (words ((List.range (W+1)).map (fun i : Nat => (i:Int))) (twoWallEntryBound W)).length

def BoundedDriftTail (W : Nat) (s : State) : Prop :=
  ∃ t p : Nat, ∃ m : Int, 0 < p ∧ m ≠ 0 ∧ m.natAbs ≤ driftLimit W ∧
    HighwayFrom s t p (m,-m) ∧ ∀ j, readColor s (t+j+p) = readColor s (t+j)

theorem strict_cut_bound_two_walls (s : State) (B : Int) (W : Nat)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (X : Int) (T : Nat) : (eastEntries X s T).length ≤ twoWallEntryBound W := by
  have hn : (eastEntries X s T).Nodup := List.filter_sublist.nodup List.nodup_range
  apply Nat.le_trans (hn.length_le_of_subset (l₂ := eastEntryTimes s (X-1) T) ?_)
    (eastEntryTimes_length_le_smaller_parity s B W hs (X-1) T)
  intro e he
  obtain ⟨heT, h⟩ := mem_eastEntries.mp he
  apply mem_eastEntryTimes.mpr
  refine ⟨heT,?_⟩
  unfold Crossing East at h
  unfold EastEntry
  omega

theorem east_strip_bounded_drift (s : State) (B : Int) (W : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W)
    (he : EscapesEast s) : BoundedDriftTail W s := by
  obtain ⟨X,h0,hw⟩ := fresh_east_cut hf
  let A := (List.range (W+1)).map (fun j : Nat => B+(j:Int))
  have hA (t : Nat) : weight (run s t).pos ∈ A := by
    obtain ⟨hl,hu⟩ := hs t
    apply List.mem_map.mpr
    let j := (weight (run s t).pos-B).toNat
    have hj : (j : Int) = weight (run s t).pos-B := Int.toNat_of_nonneg (by omega)
    exact ⟨j,List.mem_range.mpr (by omega),by omega⟩
  have hE (Y : Int) : ∃ T, ∀ n, T ≤ n → East Y (run s n) := by
    obtain ⟨T,hT⟩ := he Y
    exact ⟨T,fun n hn => by have := hT n hn; unfold East; omega⟩
  obtain ⟨t,p,m,hp,hm,hlim,hh,hr⟩ := east_pumping_bounded s A (twoWallEntryBound W) X h0 hw hE
    (strict_cut_bound_two_walls s B W hs) hA
  have hsize : (words A (twoWallEntryBound W)).length = driftLimit W := by
    unfold driftLimit
    apply words_length_eq
    simp [A]
  rw [hsize] at hlim
  have hnat : m.natAbs ≤ driftLimit W := by
    apply Int.ofNat_le.mp
    rw [Int.natAbs_of_nonneg (by omega : 0 ≤ m)]
    exact hlim
  exact ⟨t,p,m,hp,by omega,hnat,hh,hr⟩

theorem bounded_drift_unrotate_south {W : Nat} {s : State}
    (h : BoundedDriftTail W (rotateState .south s)) : BoundedDriftTail W s := by
  obtain ⟨t,p,m,hp,hm,hl,hh,hr⟩ := h
  have h' := hh.rotate .south
  rw [rotate_south_twice] at h'
  refine ⟨t,p,-m,hp,by omega,by simpa only [Int.natAbs_neg] using hl,h',?_⟩
  intro j
  simpa only [rotate_readColor] using hr j

theorem strip_bounded_drift (s : State) (B : Int) (W : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ t, B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+W) :
    BoundedDriftTail W s := by
  rcases strip_escapes_one_end s B W hs with h | h
  · exact east_strip_bounded_drift s B W hf hs h
  · apply bounded_drift_unrotate_south
    apply east_strip_bounded_drift (rotateState .south s) (-B-W) W (finiteSupport_rotate hf .south)
    · intro t
      rw [rotate_run]
      obtain ⟨hlo,hhi⟩ := hs t
      change -B-(W:Int) ≤ -(run s t).pos.1 + -(run s t).pos.2 ∧
        -(run s t).pos.1 + -(run s t).pos.2 ≤ -B-(W:Int)+(W:Int)
      unfold weight at hlo hhi
      omega
    · intro x
      obtain ⟨N,hN⟩ := h (-x)
      refine ⟨N,?_⟩
      intro t ht
      rw [rotate_run]
      change x < -(run s t).pos.1
      have := hN t ht
      omega

theorem boundedDriftTail_of_suffix {s : State} {T W : Nat}
    (h : BoundedDriftTail W (run s T)) : BoundedDriftTail W s := by
  obtain ⟨t,p,m,hp,hm,hl,hh,hr⟩ := h
  refine ⟨T+t,p,m,hp,hm,hl,?_,?_⟩
  · intro n hn
    have h := hh (n-T) (by omega)
    rw [← run_add, ← run_add, show T+(n-T+p)=n+p by omega, show T+(n-T)=n by omega] at h
    exact h
  · intro j
    have h := hr j
    unfold readColor at h ⊢
    rw [← run_add, ← run_add, show T+(t+j+p)=T+t+j+p by omega, show T+(t+j)=T+t+j by omega] at h
    exact h

theorem eventual_strip_bounded_drift (s : State) (B : Int) (W T : Nat)
    (hf : FiniteSupport s.board)
    (hs : ∀ n, T ≤ n → B ≤ weight (run s n).pos ∧ weight (run s n).pos ≤ B+W) :
    BoundedDriftTail W s := by
  apply boundedDriftTail_of_suffix (T := T)
  apply strip_bounded_drift (run s T) B W (finiteSupport_run s hf T)
  intro n
  rw [← run_add]
  exact hs _ (by omega)



#print axioms words_length_eq
#print axioms eventual_strip_bounded_drift
end LangtonsAnt.DiagonalStrip
