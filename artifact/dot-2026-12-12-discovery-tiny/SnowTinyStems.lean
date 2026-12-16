import SnowTinySquare

/-!
# Two marks: the three possible prefixes

Only turns at indices 6 and 9 branch after the opening square.
In the first case turn 9 is forced. All three paths through
index 10 have fresh queries (except index 4) up to and including
index 12 if the next turn is right. Their two marks are already
accounted for, forcing two more right turns. In each case this
creates consecutive revisits.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Tiny
open Survey

def A := [R,R,R,R,L,R,L,R,R,L,R]
def D := [R,R,R,R,L,R,R,L,R,L,R]
def E := [R,R,R,R,L,R,R,L,R,R,L]

variable {s : State} {w : List Bool} {k : Nat}

theorem stems (h : Case s) :
    white s 11≤8 ∧ (Tail s 11 A ∨ Tail s 11 D ∨ Tail s 11 E) := by
  have w5 : white s 5≤4 := by
    have := limit h (by decide : 5≤5)
    have := early s 5
    omega
  have p6 := next h.start (stay (i:=5) (k:=4) h (by decide) (by decide) w5 (by decide))
  have w6 : white s 6≤5 := pale w5
  cases c6 : readColor s 6 with
  | true =>
    have p7 := next p6 c6
    have w7 : white s 7≤5 := dark w6 c6
    have p8 := next p7 (stay (i:=7) (k:=5) h (by decide) (by decide) w7 (by decide))
    have w8 : white s 8≤6 := pale w7
    have p9 := next p8 (stay (i:=8) (k:=6) h (by decide) (by decide) w8 (by decide))
    have w9 : white s 9≤7 := pale w8
    have c9 := turn h (i:=9) (by decide) (by decide) (p9.keep rfl)
    have p10 := next p9 c9
    have w10 : white s 10≤7 := dark w9 c9
    have p11 := next p10 (stay (i:=10) (k:=7) h (by decide) (by decide) w10 (by decide))
    exact ⟨pale w10,.inl p11⟩
  | false =>
    have p7 := next p6 c6
    have w7 : white s 7≤6 := pale w6
    have c7 := turn h (i:=7) (by decide) (by decide) (p7.keep rfl)
    have p8 := next p7 c7
    have w8 : white s 8≤6 := dark w7 c7
    have p9 := next p8 (stay (i:=8) (k:=6) h (by decide) (by decide) w8 (by decide))
    have w9 : white s 9≤7 := pale w8
    cases c9 : readColor s 9 with
    | true =>
      have p10 := next p9 c9
      have w10 : white s 10≤7 := dark w9 c9
      have p11 := next p10 (stay (i:=10) (k:=7) h (by decide) (by decide) w10 (by decide))
      exact ⟨pale w10,.inr (.inl p11)⟩
    | false =>
      have p10 := next p9 c9
      have w10 : white s 10≤8 := pale w9
      have c10 := turn h (i:=10) (by decide) (by decide) (p10.keep rfl)
      exact ⟨dark w10 c10,.inr (.inr (next p10 c10))⟩

/-- Compare positions on one specified path, including its endpoint. -/
private def clear (w : List Bool) :=
  (List.range (w.length+1)).all fun i =>
    decide (i=4) || (List.range i).all fun j =>
      decide (wordPos (bits w) j≠wordPos (bits w) i)

private theorem gain (ht : Tail s k w) (hl : w.length=k) (hc : clear w=true) :
    k≤reach s (k+1) := by
  obtain ⟨j,hj,hw⟩ := ht
  rw [show j=0 by omega] at hw
  change Review.Shows s w at hw
  simp only [clear,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at hc
  have hp (i : Nat) (hi : i≤k) : wordPos (bits w) i=wordPos (readColor s) i := by
    apply congrArg Prod.fst
    apply wordTrace_congr
    intro l h
    simp only [bits,hw l (by omega),Option.getD_some]
  have hf (i : Nat) (hi : i≤k) (hn : i≠4) : Survey.fresh s i=true := by
    apply fresh_iff.mpr
    intro j hj hg
    apply ((hc i (by omega)).resolve_left hn) j hj
    rwa [hp j (by omega),hp i hi,frame_eq]
  have hg (i : Nat) (hi : i≤k+1) : i≤reach s i+(if 4<i then 1 else 0) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hr := ih (by omega)
      by_cases hh : i=4
      · have := (gap s i 1).1
        split at hr <;> split <;> omega
      have he : reach s (i+1)=reach s i+1 := by
        unfold reach
        rw [advance,hf i (by omega) hh]
        rfl
      split at hr <;> split <;> omega
  have := hg (k+1) (Nat.le_refl _)
  split at this <;> omega

private theorem finish (h : Case s) (ht : Tail s 11 w) (hw : white s 11≤8)
    (hl : w.length=11) (h₁ : clear w=true) (h₂ : clear (w++[R])=true) :
    Tail s 13 (w++[R,R]) := by
  have c11 : readColor s 11=R := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have := h.budget 12
    have hs : 11≤reach s 12 := gain ht hl h₁
    have hd : white s 12≤8 := dark hw hb
    omega
  have p12 : Tail s 12 (w++[R]) := next ht c11
  have c12 : readColor s 12=R := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have := h.budget 13
    have hs : 12≤reach s 13 := gain p12 (by simp [hl]) h₂
    have hd : white s 13≤9 := dark (pale hw) hb
    omega
  have hp := next p12 c12
  rw [List.append_assoc] at hp
  exact hp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem impossible (h : Case s) : False := by
  obtain ⟨hw,ha|hd|he⟩ := stems h
  · have hs := finish h ha hw rfl rfl rfl
    exact square h (i:=13) (by decide) (by decide) (hs.keep rfl)
  · have hs := finish h hd hw rfl rfl rfl
    exact square h (i:=13) (by decide) (by decide) (hs.keep rfl)
  · have hs := finish h he hw rfl rfl rfl
    have hu : Tail s 13 [R,R,R,L,R,R,L,R,R,L,R,R] := hs.keep rfl
    obtain ⟨h13,c13⟩ := hu.forced (by decide)
    have hr := next hs (show readColor s 13=L from c13)
    have hv : Tail s 14 [R,R,L,R,R,L,R,R,L,R,R,L] := hr.keep rfl
    exact pair h (by decide) (by decide) h13 (hv.forced (by decide)).1

theorem missing : ¬Realized 2 16 14 := by
  rintro ⟨f,_,hf,hv⟩
  exact impossible (make f hf hv)

def double : FiniteState := ⟨[(0,1),(1,1)],(0,0),.north⟩

set_option maxHeartbeats 1800000 in
theorem extra : Realized 2 13 12 := by
  exact ⟨double,by decide,rfl,by decide +kernel⟩

#print axioms stems
#print axioms impossible
#print axioms missing
#print axioms extra
end LangtonsAnt.Oblique.Clock.Snow.Tiny
