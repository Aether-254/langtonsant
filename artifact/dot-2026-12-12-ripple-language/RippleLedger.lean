import RipplePrefix

/-!
# The invoice is exactly the required black subset

In normalized coordinates the first interior pose is (0,0), north.
Its predecessor was (0,-1), so the bill tests the board before that
one flip. Repeated visits never alter the invoice.
-/
namespace LangtonsAnt.Ripple

def Light (s : State) (m : Nat) : Prop :=
  ∃ L : List Point, L.length≤m ∧ ∀ p, s.board p=true → p∈L

variable {a : State} {m n : Nat}

theorem Light.finite (h : Light a m) : FiniteSupport a.board := by
  obtain ⟨L,_,hL⟩ := h
  exact ⟨L,hL⟩

theorem Light.shift (h : Light a m) (v : Point) : Light (translate v a) m := by
  obtain ⟨L,hl,hL⟩ := h
  refine ⟨L.map (addPoint v),by simpa using hl,?_⟩
  intro p hp
  exact List.mem_map.mpr ⟨_,hL (subPoint p v) hp,addPoint_subPoint v p⟩

theorem Light.turn (h : Light a m) (r : Direction) : Light (rotateState r a) m := by
  obtain ⟨L,hl,hL⟩ := h
  refine ⟨L.map (rotatePoint r),by simpa using hl,?_⟩
  intro p hp
  exact List.mem_map.mpr ⟨_,hL (rotatePoint (inverseRotation r) p) hp,inverse_rotatePoint r p⟩

theorem untouched (a : State) (p : Point) {n : Nat}
    (hn : ∀ i, i<n → (run a i).pos≠p) : (run a n).board p = a.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change LangtonsAnt.flip (run a n).board (run a n).pos p=a.board p
    rw [flip_other _ (Ne.symm (hn n (by omega)))]
    exact ih (fun i hi => hn i (by omega))

theorem first_visit (hp : a.pos=(0,0)) (hd : a.dir=.north)
    (h : wordPos (readColor a) n ∉ roll (readColor a) n) :
    readColor a n = a.board (wordPos (readColor a) n) := by
  rw [wordPos_reads hp hd]
  apply untouched
  intro i hi he
  apply h
  exact mem_roll.mpr ⟨i,hi,by rw [wordPos_reads hp hd,wordPos_reads hp hd,he]⟩

theorem invoice_actual (hp : a.pos=(0,0)) (hd : a.dir=.north) (n : Nat) :
    invoice (readColor a) n = (roll (readColor a) n).filter (LangtonsAnt.flip a.board heel) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [invoice,roll,ih]
    by_cases he : wordPos (readColor a) n∈roll (readColor a) n
    · simp [he]
    · simp only [he,↓reduceIte,List.filter_cons,first_visit hp hd he]
      rfl

theorem normalized_heel (s : State) :
    (normalize (step s).dir (step s).pos s).pos=heel := by
  change rotatePoint (inverseRotation (step s).dir)
    (addPoint (negPoint (move s.pos (step s).dir)) s.pos)=heel
  cases (step s).dir <;>
    apply Prod.ext <;> simp [rotatePoint,move,negPoint,addPoint,inverseRotation,heel] <;> omega

theorem normalized_board (s : State) :
    LangtonsAnt.flip (canonical (step s)).board heel =
      (normalize (step s).dir (step s).pos s).board := by
  let a := normalize (step s).dir (step s).pos s
  have hc : canonical (step s)=step a := by
    exact (normalize_run (step s).dir (step s).pos s 1).symm
  rw [hc]
  change LangtonsAnt.flip (LangtonsAnt.flip a.board a.pos) heel=a.board
  rw [show a.pos=heel from normalized_heel s]
  funext p
  by_cases he : p=heel <;> simp [LangtonsAnt.flip,he]

theorem bill_le (h : Light a m) (n : Nat) : bill (guess (signal a) (key a)) n ≤ m := by
  obtain ⟨L,hl,hL⟩ := (h.shift (negPoint (step a).pos)).turn (inverseRotation (step a).dir)
  rw [right_guess,bill,invoice_actual (canonical_pos _) (canonical_dir _),normalized_board]
  refine Nat.le_trans (List.Nodup.length_le_of_subset
    ((roll_clean _ _).sublist List.filter_sublist) ?_) hl
  intro p hp
  exact hL p (List.mem_filter.mp hp).2

end LangtonsAnt.Ripple
