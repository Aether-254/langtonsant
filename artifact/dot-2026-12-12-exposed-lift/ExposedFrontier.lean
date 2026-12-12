import ExposedLift
import LocalFront

/-!
# The trimmed frontier language

A span-fourteen exposed column would admit 429 ballot words after
the two-level lift.  The word consisting of exactly the pair at levels
3 and 4 is impossible at a sufficiently fresh cut: every first entry
has height at least six, and the port score records such an entry
even if all its high bits were subsequently erased.
-/
namespace LangtonsAnt.ExposedColumn.Lift
open WhiteBarrier.RecordCorner

variable {s : State} {X B : Int} {n m : Nat}

private theorem get_segment (X B : Int) (a : Board) (i k j : Nat) (h : j<k) :
    (segment X B a i k)[j]? = some (a (site X B (i+j))) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [segment,List.getElem?_cons_succ,ih _ _ (by omega),show i+1+j=i+(j+1) by omega]

private theorem hit (g : Guard s X B n) (p : Point) (px : p.1=X)
    (hd : (run s n).board p ≠ s.board p) :
    ∃ i, i<n ∧ First s false X i := by
  have aux (k : Nat) (hk : k≤n) :
      (∃ i, i<k ∧ First s false X i) ∨
        ((run s k).board p = s.board p ∧ ∀ j, j<k → (run s j).pos.1<X) := by
    induction k with
    | zero => exact .inr ⟨rfl,by omega⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨i,hi,hf⟩ | ⟨hb,hw⟩
      · exact .inl ⟨i,by omega,hf⟩
      have hx := g.edge k (by omega)
      by_cases h : (run s k).pos.1=X
      · exact .inl ⟨k,by omega,h,hw⟩
      refine .inr ⟨?_,?_⟩
      · change flip _ _ _ = _
        have ne : p ≠ (run s k).pos := by intro e;rw [←e] at h;contradiction
        rw [flip_other _ ne,hb]
      · intro j hj
        by_cases he : j=k
        · rw [he];omega
        exact hw j (by omega)
  exact (aux n (Nat.le_refl _)).resolve_right (fun h => hd h.1)

private theorem positive_arrival (s : State) (n i : Nat) (hi : i<n)
    (hx : (run s i).pos.1=X) (hd : (run s i).dir=.east) :
    0 < arrivals X (weight (run s i).pos) s n := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [run_zero] at hx hd ⊢
      simp [arrivals,hx,hd];omega
    | succ i =>
      rw [show i+1=1+i by omega,run_add] at hx hd ⊢
      have hh := ih (step s) i (by omega) hx hd
      rw [arrivals]
      exact Nat.add_pos_right _ hh

/-- A high entrance survives in the final score, so some high cell
must still be black at a nonblank endpoint. -/
theorem high_ink (g : Guard s X B n) (hx : s.pos.1<X-10)
    (hw : ∀ p : Point, Nested.zone 10 X B p → s.board p=false)
    (hb : ∀ j, j≤n → X-11 ≤ (run s j).pos.1 → B ≤ weight (run s j).pos)
    (hr : ∀ t, t≤n → (run s t).pos.1=X → weight (run s t).pos ≤ B+2*m)
    (hf : Fresh X B m s.board) (he : (run s n).pos.1<X)
    (hne : ∃ j : Nat, j≤2*m ∧ (run s n).board (site X B j)=true) :
    ∃ j : Nat, 6≤j ∧ j≤2*m ∧ (run s n).board (site X B j)=true := by
  obtain ⟨j,hj,hj'⟩ := hne
  obtain ⟨i,hi,hi'⟩ := hit g (site X B j) rfl (by rw [hf j hj,hj'];decide)
  have hix : (run s i).pos.1=X := hi'.1
  have hid : (run s i).dir=.east := by
    cases i with
    | zero => rw [run_zero] at hix;omega
    | succ i =>
      have prev : (run s i).pos.1<X := hi'.2 i (by omega)
      have hmv : (run s (i+1)).pos = move (run s i).pos (run s (i+1)).dir := rfl
      rw [hmv] at hix
      cases hd : (run s (i+1)).dir <;> rw [hd] at hix <;>
        simp only [move] at hix <;> first | rfl | omega
  have h₆ := LocalFront.first_east_six s X B g.parity hx hw i hi'
    (fun k hk => hb k (by omega))
  let h := (weight (run s i).pos-B).toNat
  have hu := hr i (by omega) hix
  have heq : weight (run s i).pos = B+h := by unfold h;omega
  have hlo : 6 ≤ h := by omega
  have hup : h ≤ 2*m := by omega
  have hp : h%2=0 := by
    have ha := g.parity.trans (axisParity_run s i).symm
    unfold axisParity at ha
    rw [hid] at ha
    simp only [Direction.horizontal,↓reduceIte] at ha
    omega
  have hx' : s.pos.1 < X := by omega
  have ex : Exposed s X B m n := by
    intro t ht
    exact ⟨g.edge t ht,fun htx => ⟨hb t ht (by omega),hr t ht htx⟩⟩
  have hcount := positive_arrival s n i hi hix hid
  rw [heq] at hcount
  have hs := arrivals_exact g.parity hx' ex he hup hp
  have hz (k : Nat) (hk : k ≤ 2*m+1) : prefixMass X B s.board k = 0 := by
    unfold prefixMass
    induction k with
    | zero => rfl
    | succ k ih => rw [sum,ih (by omega),entry,hf _ (by omega)];rfl
  have hmass : prefixMass X B (run s n).board (2*m+1) = 0 :=
    (ballot g.parity hx' ex he hf).1
  apply Classical.byContradiction
  intro hh
  have clear (k : Nat) (hl : 6 ≤ k) (hk : k ≤ 2*m+1) :
      prefixMass X B (run s n).board k = 0 := by
    have hc (l : Nat) (hkl : k≤l) (hle : l≤2*m+1) :
        prefixMass X B (run s n).board l = prefixMass X B (run s n).board k := by
      induction hkl with
      | refl => rfl
      | @step l hkl ih =>
        have hw : (run s n).board (site X B l) = false := by
          cases hcol : (run s n).board (site X B l) with
          | false => rfl
          | true => exact (hh ⟨l,Nat.le_trans hl hkl,by omega,hcol⟩).elim
        unfold prefixMass at *
        rw [sum,ih (by omega),entry,hw];simp
    exact (hc (2*m+1) hk (by omega)).symm.trans hmass
  unfold score at hs
  rw [hz _ (by omega),hz _ (by omega),clear _ hlo (by omega),clear _ (by omega) (by omega)] at hs
  omega

/-- The tempting isolated return E4 → W2; raw levels 3 and 4 are black. -/
def lowPair : List Bool := false :: true :: true :: List.replicate 10 false

/-- Bits are ordered by height, starting at B. -/
def frontier14 : List (List Bool) :=
  ((language 6).erase lowPair).map (fun l => false :: false :: l)

set_option maxHeartbeats 5000000 in
private theorem low_mem : lowPair ∈ language 6 := by decide +kernel

theorem frontier14_size : frontier14.length = 428 := by
  rw [frontier14,List.length_map,List.length_erase_of_mem low_mem,sizes.2.2.1]

theorem frontier14_nodup : frontier14.Nodup := by
  rw [frontier14,List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp
    (fun hab e => hab (List.cons.inj (List.cons.inj e).2).2)
    ((language_nodup 6).erase lowPair)

theorem endpoint14 (g : Guard s X B n) (hx : s.pos.1<X-10)
    (hw : ∀ p : Point, Nested.zone 10 X B p → s.board p=false)
    (hb : ∀ j, j≤n → X-11 ≤ (run s j).pos.1 → B ≤ weight (run s j).pos)
    (hr : ∀ t, t≤n → (run s t).pos.1=X → weight (run s t).pos ≤ B+14)
    (hf : Fresh X B 7 s.board) (he : (run s n).pos.1<X) :
    column X B 7 (run s n).board ∈ frontier14 := by
  obtain ⟨l,hl,hl'⟩ := List.mem_map.mp (g.fourteen hr hf he).2.2.1
  refine List.mem_map.mpr ⟨l,?_,hl'⟩
  apply (List.mem_erase_of_ne _).mpr hl
  intro heq
  subst l
  have low (k : Nat) (hk : k ≤ 14) :
      (false :: false :: lowPair)[k]? = some ((run s n).board (site X B k)) := by
    change (false :: false :: lowPair) = _ at hl'
    rw [hl',column,get_segment _ _ _ _ _ _ (by omega),Nat.zero_add]
  have h3 : (run s n).board (site X B 3) = true :=
    (Option.some.inj (low 3 (by decide))).symm
  obtain ⟨j,hlj,huj,hi⟩ := high_ink (m:=7) g hx hw hb hr hf he ⟨3,by decide,h3⟩
  have h := low j huj
  rw [hi,show j=j-5+1+1+1+1+1 by omega,lowPair] at h
  simp only [List.getElem?_cons_succ,List.getElem?_replicate,ite_eq_left (by omega : j-5<10)] at h
  contradiction

#print axioms high_ink
#print axioms frontier14_size
#print axioms frontier14_nodup
#print axioms endpoint14

end LangtonsAnt.ExposedColumn.Lift

