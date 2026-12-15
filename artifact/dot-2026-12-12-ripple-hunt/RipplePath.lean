import RippleRewind

namespace LangtonsAnt.Ripple.Hunt

variable {p : Point} {d : Direction} {L : Memory} {n A B : Nat}

theorem witness (h : hunt n p d L A B=true) : Witness n p d L A B := by
  induction n generalizing p d L A B with
  | zero =>
    refine ⟨(fun q => (peek q L).getD false),?_,[],[],Nat.zero_le _,Nat.zero_le _,?_⟩
    · intro q c hc; simp only [hc]; rfl
    · intro i hi; omega
  | succ n ih =>
    cases e : peek p L with
    | some c =>
      simp only [hunt,e] at h
      apply rewind _ _ _ (ih h)
      · intro r hr; rw [e] at hr; exact (Option.some.inj hr).symm
      · simp [e]
      · simp [e]
    | none =>
      simp only [hunt,e,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with ⟨ha,h⟩|⟨hb,h⟩
      · apply rewind _ _ _ (ih h)
        · simp [e]
        · simp [e,price_twice];omega
        · simp [e,price_twice]
      · apply rewind _ _ _ (ih h)
        · simp [e]
        · simp [e,price_twice]
        · simp [e,price_twice];omega

theorem lengths {Z : List Point} (C : Board) :
    (Z.filter C).length + (Z.filter (fun p => !(C p))).length = Z.length := by
  induction Z with
  | nil => rfl
  | cons p Z ih =>
    cases h : C p <;> simp [h] <;> omega

theorem prices (h : seek A B n=true) :
    ∃ C : Board,
      let w := readColor (⟨C,(0,0),.north⟩ : State)
      bill w n ≤ A ∧ ∀ u : Nat → Bool, (∀ i, u i ≠ w i) → bill u n ≤ B := by
  obtain ⟨C,_,X,Y,hX,hY,hQ⟩ := witness h
  let a : State := ⟨C,(0,0),.north⟩
  let w := readColor a
  let R := roll w n
  let F := LangtonsAnt.flip C heel
  have hr : R.Nodup := roll_clean w n
  have hx : ∀ p, p∈R → (if F p then p∈X else p∈Y) := by
    intro p hp
    obtain ⟨i,hi,he⟩ := mem_roll.mp hp
    rw [wordPos_reads (s:=a) rfl rfl] at he
    exact hQ i hi p he rfl
  have hh : bill w n=(R.filter F).length := by
    rw [bill,invoice_actual (a:=a) rfl rfl]
  refine ⟨C,?_,?_⟩
  · change bill w n≤A
    rw [hh]
    refine Nat.le_trans (List.Nodup.length_le_of_subset (hr.sublist List.filter_sublist) ?_) hX
    intro p hp
    obtain ⟨hr',he⟩ := List.mem_filter.mp hp
    simpa only [he,↓reduceIte] using hx p hr'
  · intro u h₀
    have hl : (R.filter (fun p => !(F p))).length ≤ B := by
      refine Nat.le_trans (List.Nodup.length_le_of_subset (hr.sublist List.filter_sublist) ?_) hY
      intro p hp
      obtain ⟨hr',he⟩ := List.mem_filter.mp hp
      have neg : F p=false := by simpa using he
      simpa only [neg,Bool.false_eq_true,↓reduceIte] using hx p hr'
    have hs : bill w n + bill u n = R.length := split_bill h₀ n
    have hg := lengths (Z:=R) F
    omega

end LangtonsAnt.Ripple.Hunt
