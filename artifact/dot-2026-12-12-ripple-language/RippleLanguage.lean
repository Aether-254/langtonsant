import RippleStop

/-!
# Arbitrary infinite boards and the prefix language

A sequence is emitted by some initial board exactly when its finite
prefixes pass the check. The forward direction has a finite-board
witness for each separate prefix. In the reverse direction we use the
union of invoices for one fixed key. This board may be infinite.
-/
namespace LangtonsAnt.Ripple

variable {w x : Nat → Bool} {p : Point} {k : Bool} {j n : Nat}

theorem billed_once (hp : p∈roll w j) (h : j≤n) :
    p∈invoice w n ↔ p∈invoice w j := by
  induction h with
  | refl => exact Iff.rfl
  | @step n hn ih =>
    rw [invoice]
    split
    · exact ih
    · rename_i he
      have hne : p≠wordPos w n := by
        rintro rfl
        exact he (roll_mono w hn hp)
      split
      · simpa [hne] using ih
      · exact ih

theorem ever_billed (hp : p∈roll w n) : (∃ j, p∈invoice w j) ↔ p∈invoice w n := by
  constructor
  · rintro ⟨j,hj⟩
    rcases Nat.le_total j n with he|he
    · clear hp
      induction he with
      | refl => exact hj
      | step _ ih =>
        rw [invoice]
        split
        · exact ih
        · split
          · exact List.mem_cons_of_mem _ ih
          · exact ih
    · exact (billed_once hp he).mp hj
  · exact fun h => ⟨n,h⟩

theorem prefix_seed {C : Board} (hc : check x k n=true)
    (hm : ∀ p, p∈roll (guess x k) n → C p=decide (p∈invoice (guess x k) n)) :
    Same (readColor (step (gate C))) (guess x k) n := by
  let w := guess x k
  let a := step (seed (invoice w n))
  have he : Same (readColor a) w n := (check_iff x k n).mp hc
  have hp : a.pos=(0,0) := by simp only [a,seed,gate_step]
  have hd : a.dir=.north := by simp only [a,seed,gate_step]
  have hs : Same (readColor (step (gate C))) (readColor a) n := by
    apply follow (L:=roll w n)
    · rw [gate_step,hp]
    · rw [gate_step,hd]
    · intro p hh
      rw [gate_step]
      simp only [a,seed,gate_step,LangtonsAnt.flip]
      rw [hm p hh]
    · intro i hi
      exact mem_roll.mpr ⟨i,hi,((he.limit (Nat.le_of_lt hi)).pos).symm.trans (wordPos_reads hp hd i)⟩
  exact fun i hi => (hs i hi).trans (he i hi)

theorem realize_prefixes (hv : Valid x) (k : Bool) :
    ∃ a : State, signal a=x ∧ key a=k := by
  classical
  let w := guess x k
  let C : Board := fun p => decide (∃ j, p∈invoice w j)
  let D := dock (x 0) (x 1) k
  let a := translate D (gate C)
  have h₁ : run a 1=translate D (step (gate C)) := translate_run D _ 1
  have h₂ : run (build x k 0) 1=translate D (step (seed (invoice w 0))) := translate_run D _ 1
  have hs : signal a 1=signal (build x k 0) 1 := by
    rw [signal,signal,h₁,h₂,gate_step,seed,gate_step]
    rfl
  have hk : key a=k := by
    rw [←(build_frame x k 0).2.2,←key_run a 1,←key_run (build x k 0) 1,h₁,h₂,
      gate_step,seed,gate_step]
    rfl
  refine ⟨a,?_,hk⟩
  funext i
  have he : Same (guess (signal a) k) w i := by
    have hg := right_guess a
    rw [hk] at hg
    rw [hg]
    have h : check x k i=true := by rw [check_uniform]; exact hv i
    have hh := prefix_seed (C:=C) h (fun p hp => by
      unfold C; simp only [w,ever_billed hp])
    intro j hj
    rw [canonical,normalize_readColor,show step a=translate D (step (gate C)) from h₁,translate_readColor]
    exact hh j hj
  exact Same.recover (x:=signal a) (y:=x) (n:=i) (k:=k)
    (build_frame x k 0).1 (hs.trans (build_frame x k 0).2.1) he i (by omega)

theorem language_iff : Valid x ↔ ∃ a : State, signal a=x := by
  exact ⟨fun h => (realize_prefixes h false).imp (fun _ hh => hh.1),
    by rintro ⟨a,rfl⟩; exact valid_signal a⟩

end LangtonsAnt.Ripple
