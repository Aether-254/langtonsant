import SignBlinkPull

/-!
# No recurrent site under the no-pulse rule

Choose two visits i and i+d at a recurrent phase. An arbitrarily late
third visit w first pulls back to w−d, and that last adjacent pair
then pulls back to any desired pair i+kd, i+(k+1)d. This forces the
forbidden periodic returns even though arbitrary different-phase
pairs need not pull back at all.
-/

namespace LangtonsAnt.SignTrace.Grid.Blink

def Often (s : State) (q : Point) (P r : Nat) :=
  ∀ B, ∃ i, B≤i ∧ (run s i).pos=q ∧ i%P=r

theorem union {α : Type} (R : α → Nat → Prop) (L : List α)
    (h : ∀ a, ∃ B, ∀ j, B≤j → ¬R a j) : ∃ B, ∀ a∈L, ∀ j, B≤j → ¬R a j := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨B,hb⟩ := ih
    obtain ⟨C,hc⟩ := h a
    refine ⟨max B C,?_⟩
    intro x hx j hj
    rcases List.mem_cons.mp hx with rfl|hl
    · exact hc j (by omega)
    exact hb x hl j (by omega)

variable {s : State} {T P r i d : Nat} {q : Point}

theorem recurrent_phase (hp : 0<P) (hq : Delta.Returns s q) :
    ∃ r, Often s q P r := by
  apply Classical.byContradiction
  intro hn
  let R := fun r i => (run s i).pos=q ∧ i%P=r
  have hh (r : Nat) : ∃ B, ∀ j, B≤j → ¬R r j := by
    apply Classical.byContradiction
    intro hb
    apply hn
    refine ⟨r,?_⟩
    intro B
    apply Classical.byContradiction
    intro he
    exact hb ⟨B,fun j hj hq => he ⟨j,hj,hq⟩⟩
  obtain ⟨B,hb⟩ := union R (List.range P) hh
  obtain ⟨j,hj,he⟩ := hq B
  exact hb _ (List.mem_range.mpr (Nat.mod_lt j hp)) _ hj ⟨he,rfl⟩

theorem shift (i : Nat) (hd : P∣d) : (i+d)%P=i%P := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]

theorem impossible (h : NoPulse s T P) (hr : Often s q P r) : False := by
  obtain ⟨i,hi,he,hm⟩ := hr T
  obtain ⟨j,hj,hf,hn⟩ := hr (i+1)
  let d := j-i
  have hd : 0<d := by unfold d;omega
  have hp : P∣d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (hn.trans hm.symm))
  have hj' : i+d=j := by unfold d;omega
  apply trap s i d hd
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨w,hw,hq,hg⟩ := hr (i+d*k+d)
    have hx : w-d+d=w := by omega
    have hv : (w-d)%P=i%P := by rw [←shift (w-d) hp,hx,hg,hm]
    have hu : Meets s i (w-d) := by
      apply pull h hi (by omega) hv.symm hp
      unfold Meets
      rw [hj',hx,hf,hq]
    have hk := Nat.dvd_trans hp (Nat.dvd_mul_right d k)
    have hz := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq
      (hv.trans (shift i hk).symm))
    have hm' : Meets s (i+d*k) (i+d*k+d) := by
      apply pull h (by omega) (by omega) (shift _ hp).symm hz
      rw [show i+d*k+(w-d-(i+d*k))=w-d by omega,
        show i+d*k+d+(w-d-(i+d*k))=w by omega]
      exact (Eq.symm hu).trans (he.trans hq.symm)
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (Eq.symm hm').trans ih

theorem transient (h : NoPulse s T P) (hp : 0<P) : Delta.Transient s := by
  apply Delta.nonrecurrent.mpr
  intro q hq
  obtain ⟨r,hr⟩ := recurrent_phase hp (q:=q) (s:=s) hq
  exact impossible h hr

end LangtonsAnt.SignTrace.Grid.Blink
