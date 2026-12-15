import RippleFixture

/-!
# Exact finite prefix test and support minimum

For a given sequence of n+2 observations and proposed key, the test
checks its single canonical seed. If the test passes, its invoice is
the exact minimum number of initially black cells. Without a budget,
passing for either key implies passing for both.
-/
namespace LangtonsAnt.Ripple

variable {a b : State} {x y : Nat → Bool} {k : Bool} {m n : Nat}

theorem follow (hp : b.pos=a.pos) (hd : b.dir=a.dir) {L : List Point}
    (hf : ∀ p, p∈L → b.board p=a.board p)
    (hl : ∀ i, i<n → (run a i).pos∈L) :
    Same (readColor b) (readColor a) n := by
  have go (i : Nat) (hi : i≤n) :
      (run b i).pos=(run a i).pos ∧ (run b i).dir=(run a i).dir ∧
      ∀ p, p∈L → (run b i).board p=(run a i).board p := by
    induction i with
    | zero => exact ⟨hp,hd,hf⟩
    | succ i ih =>
      obtain ⟨he,hh,hb⟩ := ih (by omega)
      have hc := hb _ (hl i hi)
      simp only [run_succ,step,he,hh,hc,true_and]
      intro p hx
      by_cases e : p=(run a i).pos
      · subst p; simp only [flip_same,hc]
      · rw [flip_other _ e,flip_other _ e,hb _ hx]
  intro i hi
  obtain ⟨he,_,hb⟩ := go i (by omega)
  rw [readColor,readColor,he,hb _ (hl i hi)]

theorem copy_invoice (hp : a.pos=(0,0)) (hd : a.dir=.north) (n : Nat) :
    Same (readColor (step (seed (invoice (readColor a) n)))) (readColor a) n := by
  rw [seed,gate_step,invoice_actual hp hd]
  apply follow hp.symm hd.symm (L:=roll (readColor a) n)
  · intro p hx
    by_cases e : p=heel
    · subst p; simp [List.mem_filter,hx]
    · simp [LangtonsAnt.flip,List.mem_filter,hx,e]
  · intro i hi
    exact mem_roll.mpr ⟨i,hi,wordPos_reads hp hd i⟩

theorem present (a : State) (h : Same (signal a) x (n+2)) (hk : key a=k) :
    check x k n=true := by
  subst k
  have he := h.guess_eq (key a)
  rw [right_guess] at he
  rw [check_iff,←he.roll_invoice.2]
  intro i hi
  exact (copy_invoice (canonical_pos _) (canonical_dir _) n i hi).trans (he i hi)

def Realizes (x : Nat → Bool) (k : Bool) (n m : Nat) :=
  ∃ a : State, Light a m ∧ key a=k ∧ Same (signal a) x (n+2)

theorem minimal :
    Realizes x k n m ↔ check x k n=true ∧ bill (guess x k) n≤m := by
  constructor
  · rintro ⟨a,ha,rfl,h⟩
    refine ⟨present a h rfl,?_⟩
    rw [←(h.guess_eq (key a)).bill_eq]
    exact bill_le ha n
  · rintro ⟨he,hl⟩
    obtain ⟨L,hh,hL⟩ := build_light x k n
    exact ⟨build x k n,⟨L,Nat.le_trans hh hl,hL⟩,(build_frame x k n).2.2,passes he⟩

theorem both_keys (h : check x k n=true) : check x (!k) n=true := by
  let b := build x k n
  apply present (negative b)
  · intro i hi
    exact (negative_signal b i).trans (passes h i hi)
  · rw [negative_key,(show key b=k from (build_frame x k n).2.2)]

theorem check_uniform (x : Nat → Bool) (k : Bool) (n : Nat) :
    check x k n=check x false n := by
  cases k
  · rfl
  · cases ht : check x true n <;> cases hf : check x false n <;> first
    | rfl
    | have ho := both_keys ht; simp [hf] at ho
    | have ho := both_keys hf; simp [ht] at ho

theorem realizable :
    (∃ a : State, Same (signal a) x (n+2)) ↔ check x false n=true := by
  constructor
  · rintro ⟨a,h⟩
    rw [← check_uniform x (key a) n]
    exact present a h rfl
  · intro h
    exact ⟨_,passes h⟩

theorem ambiguous :
    (Realizes x true n m ∧ Realizes x false n m) ↔
    check x false n=true ∧ max (bill (guess x true) n) (bill (guess x false) n)≤m := by
  rw [minimal,minimal,check_uniform x true n,Nat.max_le]
  constructor
  · rintro ⟨⟨he,ht⟩,_,hf⟩; exact ⟨he,ht,hf⟩
  · rintro ⟨he,ht,hf⟩; exact ⟨⟨he,ht⟩,he,hf⟩

end LangtonsAnt.Ripple
