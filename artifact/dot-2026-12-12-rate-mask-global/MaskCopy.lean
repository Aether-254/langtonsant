import MaskScript

/-!
# Preserving the entire physical trajectory from a single eastern transcript
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

structure Copy (s t : State) : Prop where
  ink : ∀ p, t.board p=true → s.board (addPoint s.pos p)=true
  pos : ∀ n, (run s n).pos=addPoint s.pos (run t n).pos
  dir : ∀ n, (run s n).dir=(run t n).dir
  color : ∀ n, readColor s n=readColor t n

variable {s t : State} {q M : Nat}

/-- Initial agreement is needed only at the sites that will be queried
on the reference trajectory. -/
theorem copy_trace (hp : s.pos=t.pos) (hd : s.dir=t.dir)
    (ha : ∀ n, s.board (run s n).pos=t.board (run s n).pos) (i : Nat) :
    (run s i).pos=(run t i).pos ∧ (run s i).dir=(run t i).dir ∧
    ∀ n, (run s i).board (run s n).pos=(run t i).board (run s n).pos := by
  induction i with
  | zero => exact ⟨hp,hd,ha⟩
  | succ i ih =>
    obtain ⟨he,hf,hg⟩ := ih
    have hh : (run s i).board (run s i).pos=(run t i).board (run t i).pos :=
      (hg i).trans (congrArg _ he)
    rw [run_succ,run_succ]
    constructor
    · change move _ (turn _ _)=move _ (turn _ _)
      rw [hh,he,hf]
    constructor
    · change turn _ _=turn _ _
      rw [hh,hf]
    intro n
    change flip _ _ _=flip _ _ _
    simp only [flip,he,hg]

theorem trim_mirror (hs : ∀ n≥M, s.board (run s n).pos=false) (i : Nat) :
    (run s i).pos=(run (trim s M).toState i).pos ∧
    (run s i).dir=(run (trim s M).toState i).dir ∧
    readColor s i=readColor (trim s M).toState i := by
  have hh (n : Nat) : s.board (run s n).pos=(trim s M).toState.board (run s n).pos := by
    rw [Bool.eq_iff_iff]
    change _ ↔ decide (_∈(trim s M).black)=true
    rw [decide_eq_true_eq,trim_spec]
    refine ⟨fun h => ⟨h,n,?_,rfl⟩,And.left⟩
    exact Nat.lt_of_not_ge (fun hz => by rw [hs n hz] at h;contradiction)
  obtain ⟨he,hf,hg⟩ := copy_trace (s:=s) (t:=(trim s M).toState) rfl rfl hh i
  exact ⟨he,hf,(hg i).trans (congrArg _ he)⟩

def origin (s : State) := (-s.pos.1,-s.pos.2)

theorem centered (s : State) : (translate (origin s) s).pos=(0,0) := by
  simp [translate,addPoint,origin]
  omega

theorem trim_copy (hs : ∀ n≥M, s.board (run s n).pos=false) :
    Copy s (trim (translate (origin s) s) M).toState := by
  have ha (n : Nat) (hn : M≤n) :
      (translate (origin s) s).board (run (translate (origin s) s) n).pos=false := by
    rw [translate_run]
    simp only [translate,subPoint_addPoint,hs _ hn]
  constructor
  · intro p hp
    rw [FiniteState.toState] at hp
    have ht := ((trim_spec _ _ _).mp (of_decide_eq_true hp)).1
    change s.board (subPoint p (origin s))=true at ht
    rwa [show addPoint s.pos p=subPoint p (origin s) by
      apply Prod.ext <;> simp only [addPoint,subPoint,origin] <;> omega]
  · intro i
    rw [←(trim_mirror ha i).1,translate_run]
    apply Prod.ext <;> simp only [translate,addPoint,origin] <;> omega
  · intro i
    rw [←(trim_mirror ha i).2.1,translate_run];rfl
  intro i
  rw [←(trim_mirror ha i).2.2,translate_readColor]

theorem posts_copy (hq : 0<q) (hs : ∀ n, Posts s q n) :
    ∃ r<budget q, Copy s (start q r).toState := by
  have hg (n : Nat) (hn : memory q≤n) : s.board (run s n).pos=false := by
    have hu : n<tick q (n+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      (Nat.le_mul_of_pos_left _ (show 0<2*q by omega))
    exact (hs 0).fresh 0 (Nat.le_refl _) _ ((hs _).guard (i:=0) hq
      (by rw [Nat.zero_add];exact hn) hu)
  obtain ⟨r,hr,he⟩ := tape_index (memory q) (translate (origin s) s)
  have hd : (translate (origin s) s).dir=.east := (hs 0).face 0 (Nat.le_refl _)
  have hf : start q r=trim (translate (origin s) s) (memory q) := by
    unfold start trim
    rw [he,hd,centered]
  exact ⟨r,hr,hf.symm ▸ trim_copy hg⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.copy_trace
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.trim_mirror
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.centered
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.trim_copy
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.posts_copy
