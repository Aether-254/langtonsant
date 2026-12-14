import FoldTransfer

/-!
# Cyclic coverage of all consistent words

Only the first P letters of a candidate word are tested. A witness
is a single accepted panel input and one of its P cyclic phases.
Coordinate rotation affects the drift but leaves all read colors
unchanged.
-/

namespace LangtonsAnt
open FreshPieces FreshPieces.Fold EastExcursionReplay
variable {v : Point} {P : Nat} {w : Nat → Bool} {ys : List Int}

namespace FreshPieces.Fold

theorem test_word (ht : test v P ys=true) :
    ConsistentWord P (readColor (seed P ys)) ∧
      wordDrift P (readColor (seed P ys))=rotatePoint .west v := by
  let s := seed P ys
  let u := normalize .east s.pos s
  have hh := test_highway ht
  have hu : HighwayFrom u 0 P (rotatePoint .west v) :=
    (hh.translate (negPoint s.pos)).rotate .west
  have hf : FiniteSupport u.board :=
    finiteSupport_normalize (seed_finite P ys) .east s.pos
  have hp : u.pos=(0,0) := by
    change rotatePoint .west (addPoint (negPoint s.pos) s.pos)=(0,0)
    rw [show addPoint (negPoint s.pos) s.pos=(0,0) by
          apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega,rotatePoint_zero]
  have hd : u.dir=.north := by
    change rotateDir .west (seed P ys).dir=.north
    rw [(seed_pose _ _).2];rfl
  have he : readColor u=readColor (seed P ys) :=
    funext (normalize_readColor .east s.pos s)
  rw [←he]
  exact ⟨periodic_word_consistent_at_origin hf hp hd (test_positive ht).2 hu,
    hu.word_drift hp hd⟩

/-- A seed starts facing east, while abstract words are initialized
facing north; this is the reason for the quarter turn on the right. -/
theorem possible_iff_word (hm : 0<v.1) : possible v P=true ↔
    ∃ w : Nat → Bool, ConsistentWord P w ∧ wordDrift P w=rotatePoint .west v := by
  constructor
  · intro hp
    obtain ⟨ys,ht⟩ := possible_iff_test.mp hp
    exact ⟨_,test_word ht⟩
  · rintro ⟨w,hw,hd⟩
    obtain ⟨s,hf,hh,_⟩ := hw.realizable hw.period_pos
    have he := hh.rotate .east
    rw [hd,show rotatePoint .east (rotatePoint .west v)=v from
      inverse_rotatePoint .east v] at he
    exact he.fold_possible (finiteSupport_rotate hf .east) hm

def cycle (P : Nat) (w : Nat → Bool) (ys : List Int) : Bool :=
  (List.range P).any (fun j => (List.range P).all
    (fun i => decide (readColor (seed P ys) (j+i)=w i)))

def recognizes (v : Point) (P : Nat) (w : Nat → Bool) : Bool :=
  (words (alphabet v P) (bound v P)).any
    (fun ys => accepts v P ys && cycle P w ys)

theorem cycle_iff : cycle P w ys=true ↔
    ∃ j, j<P ∧ ∀ i, i<P → readColor (seed P ys) (j+i)=w i := by
  simp only [cycle,List.any_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]

theorem recognizes_iff : recognizes v P w=true ↔
    ∃ ys, accepts v P ys=true ∧ cycle P w ys=true := by
  simp only [recognizes,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨ys,_,h⟩
    exact ⟨ys,h⟩
  · rintro ⟨ys,ha,hc⟩
    refine ⟨ys,?_,ha,hc⟩
    rw [accepts,Bool.and_eq_true] at ha
    obtain ⟨hl,hs⟩ := admissible_iff.mp ha.1
    apply mem_words hl
    intro x hx
    have hu := hs x (List.mem_cons_of_mem 0 hx) 0 List.mem_cons_self
    rwa [Int.sub_zero] at hu

theorem recognizes_consistent (hr : recognizes v P w=true) : ConsistentWord P w := by
  obtain ⟨ys,ha,hc⟩ := recognizes_iff.mp hr
  obtain ⟨j,hj,he⟩ := cycle_iff.mp hc
  rw [accepts,Bool.and_eq_true] at ha
  have h := test_highway ha.2
  have hh : HighwayFrom (seed P ys) j P v := fun i _ => h i (Nat.zero_le i)
  exact (periodic_tail_consistent_at_start (seed_finite P ys) (by omega) hh).congr he

end FreshPieces.Fold

theorem ConsistentWord.fold_cyclic (h : ConsistentWord P w) (r : Direction)
    (hm : 0<(rotatePoint r (wordDrift P w)).1) :
    ∃ ys j, Fold.accepts (rotatePoint r (wordDrift P w)) P ys=true ∧ j<P ∧
      ∀ i, readColor (Fold.seed P ys) i=w ((j+i)%P) := by
  obtain ⟨s,hf,hh,hw⟩ := h.realizable h.period_pos
  obtain ⟨t,_,ys,_,_,ha,hr⟩ := (hh.rotate r).fold_reference (finiteSupport_rotate hf r) hm 0
  refine ⟨ys,t%P,ha,Nat.mod_lt _ h.period_pos,?_⟩
  intro i
  rw [←(hr i).2,rotate_readColor,hw,Nat.mod_add_mod]

theorem consistentWord_iff_fold (r : Direction)
    (hm : 0<(rotatePoint r (wordDrift P w)).1) :
    ConsistentWord P w ↔ Fold.recognizes (rotatePoint r (wordDrift P w)) P w=true := by
  refine ⟨?_,Fold.recognizes_consistent⟩
  intro h
  obtain ⟨ys,j,ha,hj,he⟩ := h.fold_cyclic r hm
  refine Fold.recognizes_iff.mpr ⟨ys,ha,Fold.cycle_iff.mpr
    ⟨(P-j)%P,Nat.mod_lt _ h.period_pos,?_⟩⟩
  intro i hi
  have hu : (j+((P-j)%P+i))%P=i := by
    rw [←Nat.add_assoc,Nat.add_mod_eq_add_mod_right i (Nat.add_mod_mod j (P-j) P),
      show j+(P-j)=P by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hi]
  rw [he,hu]

#print axioms FreshPieces.Fold.test_word
#print axioms FreshPieces.Fold.possible_iff_word
#print axioms ConsistentWord.fold_cyclic
#print axioms consistentWord_iff_fold

end LangtonsAnt
