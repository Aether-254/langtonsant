import SignQuotaCycle

/-!
# Every persistent line is eventually live, without stability

For each bound W from the finite-line theorem there are only finitely
many residue/offset keys to consider. Their positive implications
can be synchronized even if other, nonpersistent lines keep flickering.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota

open Bilateral Bilateral.Active

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

structure Base (s : State) (P T W : Nat) : Prop where
  bound : ∀ r d, Line s P r d → d≤W
  live : ∀ i d, T≤i → Line s P (i%P) d → Hit s i d

theorem from_core (hc : Core s P T W) : Base s P T W :=
  ⟨hc.bound,hc.live⟩

theorem one (s : State) (P d : Nat) (hp : 0<P) :
    ∃ T, ∀ i, T≤i → Line s P (i%P) d → Hit s i d := by
  let R := fun r i => i%P=r ∧ Line s P r d ∧ ¬Hit s i d
  have hh (r : Nat) : ∃ B, ∀ i, B≤i → ¬R r i := by
    by_cases he : Line s P r d
    · obtain ⟨_,_,B,hb⟩ := he
      exact ⟨B,fun i hi ⟨hm,_,hn⟩ => hn (hb i hi hm)⟩
    exact ⟨0,fun _ _ h => he h.2.1⟩
  obtain ⟨B,hb⟩ := Blink.union R (List.range P) hh
  refine ⟨B,?_⟩
  intro i hi he
  exact Classical.byContradiction (fun hn =>
    hb _ (List.mem_range.mpr (Nat.mod_lt i hp)) i hi ⟨rfl,he,hn⟩)

theorem base (s : State) (hp : 0<P) : ∃ T W, Base s P T W := by
  obtain ⟨W,hw⟩ := width s P
  let R := fun d i => Line s P (i%P) d ∧ ¬Hit s i d
  have hh (d : Nat) : ∃ B, ∀ i, B≤i → ¬R d i := by
    obtain ⟨B,hb⟩ := one s P d hp
    exact ⟨B,fun i hi ⟨he,hn⟩ => hn (hb i hi he)⟩
  obtain ⟨B,hb⟩ := Blink.union R (List.range (W+1)) hh
  refine ⟨B,W,hw,?_⟩
  intro i d hi he
  have hx := hw _ _ he
  exact Classical.byContradiction (fun hn =>
    hb _ (List.mem_range.mpr (by omega : d<W+1)) i hi ⟨he,hn⟩)

theorem Base.previous (h : Base s P T W) (hj : T+W≤j)
    (hl : Line s P r d) (he : (r+d)%P=j%P) :
    T≤j-d ∧ j-d<j ∧ (j-d)%P=r ∧ (run s (j-d)).pos=(run s j).pos := by
  have hw := h.bound _ _ hl
  have hp := hl.2.1
  have hm : (j-d)%P=r := by
    have hh := cancel (show (j-d+d)%P=(r+d)%P by rw [show j-d+d=j by omega,he])
    rwa [Nat.mod_eq_of_lt hl.1] at hh
  have hx := h.live (j-d) d (by omega) (by rwa [hm])
  rw [Hit,Delta.Same,show j-d+d=j by omega] at hx
  exact ⟨by omega,by omega,hm,hx.symm⟩

theorem Base.marked (h : Base s P T W) (hj : T+W≤j) (ha : a+W≤j)
    (hf : First s a j) : Mark s P j := by
  rintro r ⟨d,hd,he⟩
  obtain ⟨_,hi,_,hx⟩ := h.previous hj hd he
  have := h.bound _ _ hd
  exact hf _ (by omega) hi hx

theorem Base.allowance (h : Base s P T W) (a n : Nat) :
    tally (Extra s P a) a n ≤ T+W := by
  apply flat
  intro i hi he
  exact he.2 (h.marked (by omega) (by omega) he.1)

theorem Base.cap (h : Base s P T W) (a n : Nat) :
    size s a n + tally (Miss s P a) a n ≤ quota s P a n + (T+W) := by
  rw [ledger]
  exact Nat.add_le_add_left (h.allowance a n) _

end LangtonsAnt.SignTrace.Grid.Local.Quota
