import RippleStandard

/-!
# Why the leftmost read cannot be recovered

After a last visit, reversing the incoming heading and flipping just
that initial cell keeps the entire future position sequence unchanged.
Both observations can be genuinely period 104 from time zero while
one read stream fails the period test at its very first bit.
-/
namespace LangtonsAnt.Ripple

private theorem peak (f : Nat → Int) (n : Nat) :
    ∃ i, i≤n ∧ ∀ j, j≤n → f j≤f i ∧ (i<j → f j<f i) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,by intro j hj;rw [show j=0 by omega];omega⟩
  | succ n ih =>
    obtain ⟨i,hi,h⟩ := ih
    by_cases ha : f i ≤ f (n+1)
    · refine ⟨n+1,Nat.le_refl _,?_⟩
      intro j hj
      by_cases he : j=n+1
      · rw [he];omega
      · have := h j (by omega);omega
    · refine ⟨i,by omega,?_⟩
      intro j hj
      by_cases he : j=n+1
      · rw [he];omega
      · exact h j (by omega)

theorem last_crest {s : State} (h : HighwayFrom s 0 104 (-2,-2)) :
    ∃ i, i<104 ∧ ∀ n, 0<n → (run (run s i) n).pos ≠ (run s i).pos := by
  let f := fun n => (run s n).pos.1
  obtain ⟨i,hi,hh⟩ := peak f 103
  have hall (m : Nat) : f m≤f i ∧ (i<m → f m<f i) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases he : m≤103
      · exact hh _ he
      · obtain ⟨j,rfl⟩ : ∃ j,m=j+104 := ⟨m-104,by omega⟩
        have := ih j (by omega)
        have hf : f (j+104)=f j-2 := by unfold f;rw [(h j (by omega)).1];dsimp;omega
        omega
  refine ⟨i,by omega,?_⟩
  intro n hn he
  rw [← run_add] at he
  have hl := (hall (i+n)).2 (by omega)
  unfold f at hl
  rw [he] at hl
  omega

private def changed (s : State) (p : Point) : State := {s with board:=flip s.board p}

def reversed (s : State) : State :=
  {s with board:=flip s.board s.pos,dir:=s.dir.left.left}

private theorem reverse_first (s : State) : step (reversed s)=changed (step s) s.pos := by
  have ht (d : Direction) (c : Bool) : turn (!c) d.left.left=turn c d := by
    cases d <;> cases c <;> rfl
  simp only [step,reversed,changed,flip_same,ht]

private theorem changed_step (s : State) {p : Point} (h : s.pos≠p) :
    step (changed s p)=changed (step s) p := by
  have hg : flip (flip s.board p) s.pos = flip (flip s.board s.pos) p := by
    funext q
    by_cases hp : q=p <;> by_cases hs : q=s.pos <;> simp [flip,hp,hs] <;> grind
  simp only [changed,step,flip_other _ h,hg]

private theorem later {s : State} (h : ∀ n, 0<n → (run s n).pos≠s.pos) (n : Nat) :
    run (reversed s) (n+1) = changed (run s (n+1)) s.pos := by
  induction n with
  | zero => exact reverse_first s
  | succ n ih =>
    rw [run_succ,ih,changed_step _ (h _ (by omega))]
    rfl

theorem reverse_trace {s : State} (h : ∀ n, 0<n → (run s n).pos≠s.pos) :
    (∀ n, (run (reversed s) n).pos=(run s n).pos) ∧
    readColor (reversed s) 0 ≠ readColor s 0 ∧
    ∀ n, 0<n → readColor (reversed s) n=readColor s n := by
  refine ⟨?_,?_,?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ n => rw [later h];rfl
  · simp [readColor,reversed]
  · intro n hn
    obtain ⟨j,rfl⟩ : ∃ j,n=j+1 := ⟨n-1,by omega⟩
    rw [readColor,later h]
    exact flip_other _ (h _ hn)

theorem sharp :
    ∃ a b : State, FiniteSupport a.board ∧ FiniteSupport b.board ∧
      (∀ n, (run a n).pos=(run b n).pos) ∧
      (∀ n, signal a n=signal b n) ∧ readColor a 0≠readColor b 0 ∧
      Periodic (signal b) 0 104 ∧ ¬Periodic (readColor b) 0 104 ∧
      Periodic (readColor b) 1 104 ∧ EventuallyStandard a ∧ EventuallyStandard b := by
  obtain ⟨i,_,hi⟩ := last_crest highwaySeed_highway
  let a := run highwaySeed.toState i
  let b := reversed a
  have hf : FiniteSupport a.board := finiteSupport_run _ highwaySeed_finite i
  have hg : FiniteSupport b.board := finiteSupport_flip hf a.pos
  have hh : HighwayFrom a 0 104 (-2,-2) := by
    intro n _
    unfold a
    rw [← run_add,← run_add,← Nat.add_assoc]
    exact highwaySeed_highway _ (by omega)
  obtain ⟨hp,hn,hr⟩ := reverse_trace hi
  have hx (n : Nat) : signal a n=signal b n := congrArg mark (hp n).symm
  have ha := emits hh (by unfold DiagonalDrift;decide)
  have hb : Periodic (signal b) 0 104 := by
    intro n _
    rw [← hx,← hx,ha _ (by omega)]
  refine ⟨a,b,hf,hg,fun n => (hp n).symm,hx,Ne.symm hn,hb,?_,reads hb,
    (standard_iff hf).mpr ⟨0,ha⟩,(standard_iff hg).mpr ⟨0,hb⟩⟩
  intro h
  have eq := h 0 (by decide)
  exact hn (eq.symm.trans ((hr 104 (by decide)).trans (hh.reads_periodic (by decide))))

end LangtonsAnt.Ripple
