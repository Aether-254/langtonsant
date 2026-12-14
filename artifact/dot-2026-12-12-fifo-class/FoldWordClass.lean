import FoldClass

/-!
# At most m successful lists for a single cyclic read word

Identical reads align headings as well as turn sequences when the
displacement is fixed and nonzero. Thus a cyclic match by itself is
enough for the translated-tail counting bound.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s u : State} {i j P : Nat} {v : Point} {w : Nat → Bool}
  {l r : List Int}

private theorem anchor (h : HighwayFrom s 0 P v) (i : Nat) :
    HighwayFrom (run s i) 0 P v := by
  intro n _
  rw [←run_add,←run_add,←Nat.add_assoc]
  exact h _ (Nat.zero_le _)

private theorem relative_drift (h : HighwayFrom s 0 P v) :
    wordDrift P (readColor s)=rotatePoint (inverseRotation s.dir) v := by
  let q := normalize s.dir s.pos s
  have hh : HighwayFrom q 0 P (rotatePoint (inverseRotation s.dir) v) :=
    (h.translate (negPoint s.pos)).rotate _
  have hp : q.pos=(0,0) := by
    change rotatePoint _ (addPoint (negPoint s.pos) s.pos)=(0,0)
    rw [show addPoint (negPoint s.pos) s.pos=(0,0) by
          apply Prod.ext <;> simp only [addPoint,negPoint] <;> omega,rotatePoint_zero]
  have hd : q.dir=.north := by
    change rotateDir (inverseRotation s.dir) s.dir=.north
    have he := rotateDir_inverse s.dir .north
    rwa [rotateDir_north] at he
  rw [←show readColor q=readColor s from funext (normalize_readColor _ _ _)]
  exact hh.word_drift hp hd

private theorem orient (hm : 0<v.1) {d d' : Direction}
    (h : rotatePoint (inverseRotation d) v=rotatePoint (inverseRotation d') v) :
    d=d' := by
  cases d <;> cases d' <;> first | rfl | simp only [inverseRotation,rotatePoint,Prod.ext_iff] at h;omega

theorem synced_block (hs : HighwayFrom s 0 P v) (hu : HighwayFrom u 0 P v)
    (hp : 0<P) (hm : 0<v.1)
    (hc : ∀ n, n<P → readColor s (i+n)=readColor u (j+n)) :
    Synced s u i j (subPoint (run s i).pos (run u j).pos) := by
  have hs' := anchor hs i
  have hu' := anchor hu j
  have he (n : Nat) : readColor (run s i) n=readColor (run u j) n := by
    have hx := (hs'.word_blocks (n/P) (n%P)).2
    have hy := (hu'.word_blocks (n/P) (n%P)).2
    rw [Nat.div_add_mod] at hx hy
    rw [hx,hy]
    have hh := hc (n%P) (Nat.mod_lt _ hp)
    simp only [readColor,run_add] at hh
    exact hh
  have hd : (run s i).dir=(run u j).dir := by
    apply orient hm
    rw [←relative_drift hs',←relative_drift hu',funext he]
  have hx : (run s i).pos=addPoint (run u j).pos (subPoint (run s i).pos (run u j).pos) := by
    apply Prod.ext <;> simp only [addPoint,subPoint] <;> omega
  intro n
  have hg := synced_of_reads hx hd he n
  rwa [Nat.zero_add,←run_add,←run_add] at hg

theorem same_cycle_represents (hl : test v P l=true) (hr : test v P r=true)
    (hc : cycle P w l=true) (hc' : cycle P w r=true) :
    Represents v P (seed P r) l := by
  obtain ⟨i,_,hi⟩ := cycle_iff.mp hc
  obtain ⟨j,_,hj⟩ := cycle_iff.mp hc'
  obtain ⟨hm,hp⟩ := test_positive hl
  exact ⟨hl,i,j,_,synced_block (test_highway hl) (test_highway hr) hp hm
    (fun n hn => (hi n hn).trans (hj n hn).symm)⟩

theorem cycle_bound {L : List (List Int)} (hd : L.Nodup)
    (h : ∀ l, l∈L → test v P l=true ∧ cycle P w l=true) :
    L.length≤v.1.toNat := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons r L =>
    obtain ⟨hr,hc'⟩ := h r List.mem_cons_self
    refine class_bound (P:=P) (s:=seed P r) hd ?_
    intro l hl
    obtain ⟨ht,hc⟩ := h l hl
    exact same_cycle_represents ht hr hc hc'

#print axioms synced_block
#print axioms same_cycle_represents
#print axioms cycle_bound

end LangtonsAnt.FreshPieces.Fold
