import BeamRaw

/-!
# The observed progression of marks perpetuates itself; other marks are free
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam

variable {v : View} {t q n T P : Nat} {w : Point}

theorem leading (h : HighwayFrom v.s T P w) (he : v.hi (T+P)=v.hi T+w.1)
    (hn : T≤n) : v.hi (n+P)=v.hi n+w.1 := by
  induction n with
  | zero => simpa only [show T=0 by omega] using he
  | succ n ih =>
    by_cases ht : T=n+1
    · subst T;exact he
    have ha := ih (by omega)
    have hx : v.x (n+1+P)=v.x (n+1)+w.1 := congrArg Prod.fst (h _ hn).1
    rw [show n+1+P=n+P+1 by omega] at hx ⊢
    rw [(v.edge_step (n+P)).2,(v.edge_step n).2,hx,ha]
    omega

theorem next_mark (h : HighwayFrom v.s T P w) (he : v.hi (T+P)=v.hi T+w.1)
    (hn : T≤n) (hp : v.front n) (hd : v.facing n=.east) :
    v.front (n+P) ∧ v.facing (n+P)=.east := by
  have ha := leading h he hn
  have hx := (v.east_at hp hd).1
  have hr := h (n+1) (by omega)
  rw [Nat.add_right_comm] at hr
  have hv : v.x (n+P+1)=v.x (n+1)+w.1 := congrArg Prod.fst hr.1
  exact ⟨(v.front_iff _).mpr (.inl (.inr (by omega))),hr.2.trans hd⟩

theorem Spokes.all_east (h : Spokes v t q (q+samples q)) (hq : 0<q) (hl : v.Legit)
    (hd : v.facing (t+tick q q)=.east) (n : Nat) :
    v.front (t+tick q n) ∧ (q≤n → v.facing (t+tick q n)=.east) := by
  obtain ⟨i,j,hi,hj,hc⟩ := duplicate (run v.s (launch t q)) q
  obtain ⟨w,_,hg,_⟩ := h.east hq hl hi hj hc hd
  let T := launch t q+tick q i
  let P := tick q (j-i)
  have hu : T=t+tick q (q+i)+1 := by rw [tick_add];unfold T launch;omega
  have hv : T+P=t+tick q (q+j)+1 := by
    have hh := pair_tick q (Nat.le_of_lt hi)
    rw [hu,tick_add,tick_add];unfold P;omega
  have hb (r : Nat) (hr : r≤samples q) :
      v.hi (t+tick q (q+r)+1)=v.x (t+tick q (q+r)+1) :=
    (v.east_at (h _ (by omega)) (h.facing hq hd (by omega))).2.1
  have he : v.hi (T+P)=v.hi T+w.1 := by
    have hx : v.x (T+P)=v.x T+w.1 := congrArg Prod.fst (hg T (Nat.le_refl _)).1
    rw [hv,hu] at hx ⊢
    rw [hb j (by unfold samples;omega),hb i (by unfold samples;omega)]
    exact hx
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n≤q+samples q
    · refine ⟨h n hn,fun hz => ?_⟩
      have := h.facing hq hd (i:=n-q) (by omega)
      rwa [Nat.add_sub_of_le hz] at this
    have hj' : j≤samples q := by unfold samples;omega
    let a := n-(j-i)
    have ha : q+i<a := by unfold a;omega
    obtain ⟨hp,hf⟩ := ih a (by unfold a;omega)
    have ht : T≤t+tick q a := by
      have hl : tick q (q+i)<tick q a := Nat.mul_lt_mul_of_pos_left ha (by omega)
      omega
    have hh := next_mark hg he ht hp (hf (by omega))
    rw [Nat.add_assoc,←tick_add,show a+(j-i)=n by unfold a;omega] at hh
    exact ⟨hh.1,fun _ => hh.2⟩

theorem Spokes.all (h : Spokes v t q (q+samples q)) (hq : 0<q) (hl : v.Legit)
    (n : Nat) : v.front (t+tick q n) := by
  cases hd : v.facing (t+tick q q) with
  | east => exact (h.all_east hq hl hd n).1
  | north => exact (v.yaw_front _).mp (h.yaw.all_east hq (v.yaw_legit hl)
      (by rw [View.yaw_facing,hd];rfl) n).1
  | west => exact (v.yaw_front _).mp ((v.yaw.yaw_front _).mp (h.yaw.yaw.all_east
      hq (v.yaw.yaw_legit (v.yaw_legit hl))
      (by rw [View.yaw_facing,View.yaw_facing,hd];rfl) n).1)
  | south => exact (v.yaw_front _).mp ((v.yaw.yaw_front _).mp ((v.yaw.yaw.yaw_front _).mp
      (h.yaw.yaw.yaw.all_east hq (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)))
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,hd];rfl) n).1))

theorem spokes_iff (hq : 0<q) (hl : v.Legit) :
    Spokes v t q (q+samples q) ↔ ∀ i, v.front (t+tick q i) :=
  ⟨fun h => h.all hq hl,fun h i _ => h i⟩

end LangtonsAnt.FinitePassage.Pulse.Beam

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.leading
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.next_mark
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Spokes.all_east
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Spokes.all
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.spokes_iff
