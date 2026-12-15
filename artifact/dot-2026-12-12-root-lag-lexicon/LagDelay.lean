import LagFloor

/-!
# Delaying black evictions

At transition j+W the only position that can leave the W-step
history has timestamp j. It leaves exactly if it was not queried
again at times j+1 through j+W inclusive. For an aligned width,
extending this interval by one, two or three steps cannot produce
another visit, and its final color is unchanged as well.
-/

namespace LangtonsAnt.BlackCountBound.Lag

variable {s : State} {p : Point} {j k V W r a : Nat}

theorem departure (s : State) (hW : 0<W) (j : Nat) (p : Point) :
    p∈cacheEviction s W (j+W) ↔
      p=(run s j).pos ∧ (run s (j+W+1)).board p=true ∧
      ∀ k, j<k → k≤j+W → (run s k).pos≠p := by
  constructor
  · intro h
    have ht := cacheEviction_position s W (j+W) p h
    rw [Nat.add_sub_cancel] at ht
    obtain ⟨ha,hb⟩ := List.mem_filter.mp h
    refine ⟨ht,(List.mem_filter.mp ha).2,?_⟩
    intro k hk hu he
    exact of_decide_eq_true hb ((mem_recentCells _ _ _ _).mpr ⟨k,by omega,by omega,he⟩)
  · rintro ⟨hp,hb,he⟩
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_filter.mpr ⟨(mem_recentCells _ _ _ _).mpr
        ⟨j,by omega,Nat.le_refl _,hp.symm⟩,hb⟩
    · apply decide_eq_true
      intro h
      obtain ⟨k,hk,hu,ht⟩ := (mem_recentCells _ _ _ _).mp h
      exact he _ (by omega) (by omega) ht

theorem disjoint (hv : V%4=0) (hr : r<4)
    (hl : j+V<k) (hu : k≤j+(V+r)) (s : State) :
    (run s k).pos≠(run s j).pos := by
  intro he
  have := multiples he.symm (by omega)
  omega

theorem color (hv : V%4=0) (hr : r<4) (s : State) (j : Nat) :
    (run s (j+(V+r)+1)).board (run s j).pos =
      (run s (j+V+1)).board (run s j).pos := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hn := disjoint hv hr (j:=j) (k:=j+(V+(r+1))) (by omega) (Nat.le_refl _) s
    rw [run_succ]
    have ht := ih (by omega)
    rw [show j+(V+r)+1=j+(V+(r+1)) by omega] at ht
    simpa only [step,flip,ite_eq_right (Ne.symm hn)] using ht

theorem shifted (hp : 0<V) (hv : V%4=0) (hr : r<4)
    (s : State) (j : Nat) (p : Point) :
    p∈cacheEviction s (V+r) (j+(V+r)) ↔ p∈cacheEviction s V (j+V) := by
  rw [departure s (by omega : 0<V+r),departure s hp]
  constructor
  · rintro ⟨rfl,hb,hq⟩
    rw [color hv hr] at hb
    exact ⟨rfl,hb,fun k hl hu => hq k hl (by omega)⟩
  · rintro ⟨rfl,hb,hq⟩
    rw [color hv hr]
    refine ⟨rfl,hb,?_⟩
    intro k hl hu
    by_cases ht : k≤j+V
    · exact hq k hl ht
    exact disjoint hv hr (by omega) hu s

theorem nodup (s : State) (W t : Nat) :
    (cacheEviction s W t).Nodup :=
  ((nodup_recentCells s W t).filter _).filter _

theorem delayed (hp : 0<V) (hv : V%4=0) (hr : r<4) (ha : V≤a) (s : State) :
    (cacheEviction s (V+r) (a+r)).length = (cacheEviction s V a).length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (nodup _ _ _) (nodup _ _ _)).mpr
  have ht := shifted hp hv hr s (a-V)
  rwa [←Nat.add_assoc,Nat.sub_add_cancel ha] at ht

theorem evictions (hp : 0<V) (hv : V%4=0) (hr : r<4) (ha : V≤a)
    (s : State) (n : Nat) :
    evictionCount s (V+r) (a+r) n=evictionCount s V a n := by
  unfold evictionCount
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFrom,sumFrom,ih,show a+r+n=a+n+r by omega,delayed hp hv hr (by omega)]

end LangtonsAnt.BlackCountBound.Lag
