import SearchFrame

namespace LangtonsAnt.DiagonalStrip.Fresh.Search
open RootWord

/-- A productive starting phase. In this frame the ant arrives north
at the origin and reads black. The advancing diagonal is (-d,d). -/
structure Seed (W p : Nat) (w : Nat → Bool) (s : State) : Prop where
  root : RootBounds W p w
  start : prefixBits 6 w = front
  pos : s.pos = (0,0)
  dir : s.dir = .north
  reads : readColor s = w
  white : ∀ q : Point, q.1 < q.2 → s.board q = false
  strip : ∀ i j, weight (run s i).pos - weight (run s j).pos ≤ (W:Int)
  peak : ∀ i ≤ p, (run s i).pos.2 - (run s i).pos.1 ≤ 2*(magnitude p w : Int)
  finish : HighwayFrom s 0 p (-(magnitude p w : Int),(magnitude p w : Int))

theorem seed_of_root {W p : Nat} {w : Nat → Bool} (h : RootBounds W p w) :
    ∃ m s, Seed W p (fun i => w (m+i)) s := by
  have hc := h.consistent
  have hp := h.least.1
  have he := h.least.2.1.repeat_eq
  let v := wordDrift p w
  let a := sgnOne v.1
  let b := sgnOne v.2
  obtain ⟨_,m,hm,hrec,hpair⟩ := hc.record_data hp
  rw [he] at hrec hpair
  have hread (n : Nat) (hn : p*(2*p) ≤ n) :
      prescribedBoard w n (wordPos w n) = w n := by
    have := hc.prescribed_read hp n hn
    rwa [he] at this
  obtain ⟨h0,h1,h2,h3,h4,h5,_⟩ := record_pair (sgnOne_unit _) (sgnOne_unit _)
    hread hm hrec hpair
  let o := wordPos w m
  let r := (wordTrace w m).2
  let u := prescribedState w m
  let s := normalize r o u
  let z := fun i => w (m+i)
  have hd : (wordTrace w (m+1)).2 = r.left := by
    change turn (w m) r = r.left
    rw [h0]; rfl
  have hg : gain a b (wordTrace w (m+1)).2 = 1 := by
    have h1' := hrec m (by omega)
    change linearForm a b (wordPos w m) <
      linearForm a b (move (wordPos w m) (wordTrace w (m+1)).2) at h1'
    rw [linearForm_move_gain] at h1'
    have ha : UnitSign a := sgnOne_unit _
    have hb : UnitSign b := sgnOne_unit _
    rcases gain_unit ha hb (wordTrace w (m+1)).2 with h'|h' <;> omega
  have hg' : gain a b r = 1 := by
    rw [hd] at hpair
    have he' : r.left.right = r := by cases r <;> rfl
    rwa [he'] at hpair
  obtain ⟨hframe,hl⟩ := frame r v h.shape.diag h.nonunit hg' (by rw [← hd]; exact hg)
  have hr (i : Nat) : run u i = prescribedState w (m+i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run_succ,ih,prescribedState_step (hread _ (by omega)),Nat.add_assoc]
  have hs : readColor s = z := by
    funext i
    rw [show readColor s i = readColor u i from normalize_readColor r o u i]
    unfold readColor
    rw [hr]
    exact hread _ (by omega)
  have hs0 : s.pos = (0,0) := by
    have h' : addPoint (negPoint o) o = (0,0) := by
      apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega
    change rotatePoint (inverseRotation r) (addPoint (negPoint o) o) = _
    rw [h',rotatePoint_zero]
  have hsd : s.dir = .north := by
    change rotateDir (inverseRotation r) r = .north
    simpa only [rotateDir_north] using rotateDir_inverse r .north
  have hu : HighwayFrom u 0 p v := by
    intro n _
    rw [hr,hr,← Nat.add_assoc]
    have htr := trace_period h.least.2.1 hc.1 (m+n)
    constructor
    · simpa only [prescribedState,wordPos,addPoint,Int.add_comm,v] using
        congrArg Prod.fst htr
    · simpa only [prescribedState] using congrArg Prod.snd htr
  have hv : HighwayFrom s 0 p (rotatePoint (inverseRotation r) v) :=
    (hu.translate (negPoint o)).rotate (inverseRotation r)
  have heq : wordDrift p z = rotatePoint (inverseRotation r) v := by
    rw [← hs]; exact hv.word_drift hs0 hsd
  have hmag : magnitude p z = magnitude p w := by
    rw [magnitude,heq,hframe]
    simp only [Int.natAbs_neg,Int.natAbs_natCast]; rfl
  have hstrip : ∀ i j, weight (run s i).pos - weight (run s j).pos ≤ (W:Int) := by
    obtain ⟨α,hv',hp'⟩ := all_heights h
    intro i j
    rw [show s = normalize r o u by rfl,normalize_run,normalize_run,hr,hr]
    have hh := oriented_strip h.nonunit hframe hv' o (wordPos w (m+i)) (wordPos w (m+j))
    rcases hh with hh|hh
    · exact Int.le_trans (Int.le_of_eq hh) (hp' _ _)
    · exact Int.le_trans (Int.le_of_eq hh) (hp' _ _)
  have hshape : Shape W p z := by
    refine ⟨true,?_,fun i _ j _ => ?_⟩
    · rw [heq,hframe]; simp [transverse]; omega
    · rw [← hs,wordPos_reads hs0 hsd,wordPos_reads hs0 hsd]
      exact hstrip i j
  have hpeak (j : Nat) (hj : j ≤ p) :
      (run s j).pos.2 - (run s j).pos.1 ≤ 2*(magnitude p z : Int) := by
    have hpm : p ≤ m := by
      have := Nat.le_mul_of_pos_right p (show 0 < 2*p by omega)
      omega
    let k := m+j-p
    have hk : k+p = m+j := by unfold k; omega
    have hprior : linearForm a b (wordPos w k) < linearForm a b (wordPos w (m+1)) :=
      hrec k (by unfold k; omega)
    have hnext : wordPos w (m+1) = move o (wordTrace w (m+1)).2 := rfl
    rw [hnext,linearForm_move_gain,hg] at hprior
    have hper : wordPos w (m+j) = addPoint v (wordPos w k) := by
      rw [← hk]; exact congrArg Prod.fst (trace_period h.least.2.1 hc.1 k)
    have hbase : rotatePoint r (run s j).pos = addPoint (negPoint o) (wordPos w (m+j)) := by
      rw [show s = normalize r o u by rfl,normalize_run,hr]
      exact inverse_rotatePoint _ _
    have hshift : linearForm a b (rotatePoint r (run s j).pos) =
        (run s j).pos.2 - (run s j).pos.1 := hl _
    rw [hbase,hper,addPoint,addPoint,linearForm_add,linearForm_add] at hshift
    have hneg : linearForm a b (negPoint o) = -linearForm a b o := by
      simp only [linearForm,negPoint,Int.mul_neg]; omega
    have hform : linearForm a b v = 2*(magnitude p w : Int) := by
      have hh := linearForm_sgnOne v
      rw [driftL1,show v.2.natAbs = v.1.natAbs from h.shape.diag] at hh
      change linearForm (sgnOne v.1) (sgnOne v.2) v = 2*(v.1.natAbs : Int)
      omega
    rw [hmag]
    omega
  refine ⟨m,s,⟨?_,?_,hs0,hsd,hs,normalized_white hrec hl hg,hstrip,hpeak,?_⟩⟩
  · change RootBounds W p z
    have hc' := periodic_word_consistent_at_origin
      (finiteSupport_normalize (prescribedBoard_finite w m) r o) hs0 hsd hp hv
    rw [hs] at hc'
    exact ⟨shifted_least h.least m,hc',hshape,hmag.symm ▸ h.nonunit,
      by rw [hmag]; exact h.small,by rw [hmag]; exact h.low,by rw [hmag]; exact h.high⟩
  · change [w m,w (m+1),w (m+2),w (m+3),w (m+4),w (m+5)] = front
    rw [h0,h1,h2,h3,h4,h5,front]
  · change HighwayFrom s 0 p (-(magnitude p z : Int),(magnitude p z : Int))
    rw [hmag,← show rotatePoint (inverseRotation r) v =
      (-(magnitude p w : Int),(magnitude p w : Int)) from hframe]
    exact hv

#print axioms seed_of_root
end LangtonsAnt.DiagonalStrip.Fresh.Search
