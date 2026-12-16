import SignLocalWindow

/-!
# A persistent return from one phase

A line (r,d) means that every sufficiently late query at phase r
is repeated d steps later. The threshold is allowed to depend on
the line. Only positive offsets are counted.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

def Line (s : State) (P r d : Nat) :=
  r<P ∧ 0<d ∧ ∃ B, ∀ i, B≤i → i%P=r → Hit s i d

variable {s : State} {T P r n d i : Nat}

theorem point (hr : r<P) (B : Nat) : ∃ i, B≤i ∧ i%P=r := by
  have hb := Nat.le_mul_of_pos_left B (by omega : 0<P)
  exact ⟨r+P*B,by omega,(Blink.shift r (Nat.dvd_mul_right _ _)).trans (Nat.mod_eq_of_lt hr)⟩

theorem line (hp : 0<P) (hd : 0<d)
    (h : ∀ k, T≤k → (Hit s k d ↔ Hit s (k+P) d)) (hi : T≤i) :
    Hit s i d ↔ Line s P (i%P) d := by
  constructor
  · intro he
    refine ⟨Nat.mod_lt _ hp,hd,i,?_⟩
    intro j hj hm
    have hx := (iterate h hi (Nat.dvd_of_mod_eq_zero
      (Nat.sub_mod_eq_zero_of_mod_eq hm))).mp he
    rwa [Nat.add_sub_cancel' hj] at hx
  rintro ⟨_,_,B,hb⟩
  apply (iterate h hi (Nat.dvd_mul_right P B)).mpr
  have ht := Nat.le_mul_of_pos_left B hp
  exact hb _ (by omega) (Blink.shift _ (Nat.dvd_mul_right _ _))

theorem window_lines (h : Stable s P) (hp : 0<P) (n : Nat) :
    ∃ T, ∀ i d, T≤i → 0<d → d<n → (Hit s i d ↔ Line s P (i%P) d) := by
  obtain ⟨T,ht⟩ := h n
  exact ⟨T,fun _ _ hi hd hn => line hp hd (fun k hk => at_start.mp ht k _ hk hn) hi⟩

theorem cofinal (h : Stable s P) (hp : 0<P) (hd : 0<d) :
    Line s P r d ↔ ∀ B, ∃ i, B≤i ∧ i%P=r ∧ Hit s i d := by
  constructor
  · rintro ⟨hr,_,T,ht⟩ B
    obtain ⟨i,hi,hm⟩ := point hr (max T B)
    exact ⟨i,by omega,hm,ht i (by omega) hm⟩
  intro he
  obtain ⟨T,ht⟩ := finite.mp h d
  obtain ⟨i,hi,rfl,hh⟩ := he T
  exact (line hp hd ht hi).mp hh

theorem Line.clock (h : Line s P r d) : d%4=0 := by
  obtain ⟨hr,_,B,hb⟩ := h
  obtain ⟨i,hi,hm⟩ := point hr B
  have he := Wall.clock (hb i hi hm)
  omega

theorem Line.off (h : Line s P r d) : d%P≠0 := by
  intro he
  obtain ⟨hr,hd,B,hb⟩ := h
  obtain ⟨i,hi,hm⟩ := point hr B
  apply Blink.trapped_pair (s:=s) (i:=i) hd (Nat.dvd_of_mod_eq_zero he)
  intro b hh
  rw [show i+d+b=i+b+d by omega]
  exact Eq.symm (hb (i+b) (by omega) ((Blink.shift i hh).trans hm))

end LangtonsAnt.SignTrace.Grid.Local
