import SignQuotaAnchor

/-!
# A start-time allowance for eventual reset geometry

After the onset every source phase is a first visit relative to
the onset. Comparing with a window that starts earlier costs at most
the number of indices trimmed, not an allowance per period.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota

open Bilateral Bilateral.Active

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

theorem inside (s : State) (ha : a≤b) (hn : b+m≤a+n) :
    size s b m ≤ size s a n := by
  apply (nodup s b m).length_le_of_subset
  intro p hp
  obtain ⟨i,hi,hj,hp⟩ := contains.mp hp
  exact contains.mpr ⟨i,by omega,by omega,hp⟩

theorem marking (he : Equal s s T (T+P)) (hp : 0<P)
    (ha : T≤a) (hm : Mark s P j) : First s a j := by
  intro i hi hj hx
  let d := j-i
  have hd : 0<d := by unfold d;omega
  have ht := at_start.mp (strips.mp he (d+1))
  have hh : Hit s i d := by
    rw [Hit,Delta.Same,show i+d=j by unfold d;omega]
    exact hx.symm
  have hl := (line hp hd (fun k hk => ht k d hk (by omega)) (by omega : T≤i)).mp hh
  apply hm (i%P)
  exact ⟨d,hl,by rw [Nat.mod_add_mod,show i+d=j by unfold d;omega]⟩

theorem lower (he : Equal s s T (T+P)) (hp : 0<P) (ha : T≤a) (n : Nat) :
    quota s P a n ≤ size s a n := by
  rw [count]
  exact compare (fun _ _ _ => marking he hp ha)

theorem trimmed (he : Equal s s T (T+P)) (hp : 0<P) (a n : Nat) :
    quota s P a n ≤ size s a n + (T-a) := by
  by_cases hx : n≤T-a
  · exact Nat.le_trans (cap _ _ _) (by omega)
  have hb := lower he hp (by omega : T≤a+(T-a)) (n-(T-a))
  have hu := inside s (by omega : a≤a+(T-a)) (by omega : a+(T-a)+(n-(T-a))≤a+n)
  have hh := split (Mark s P) a (T-a) (n-(T-a))
  rw [show T-a+(n-(T-a))=n by omega] at hh
  have := cap (Mark s P) a (T-a)
  unfold quota at hb ⊢
  omega

def AtQuota (s : State) (P a : Nat) :=
  ∃ C, ∀ B, ∃ n, B≤n ∧ quota s P a n ≤ size s a n + C

theorem AtQuota.new (h : AtQuota s P a) (hp : 0<P) : ∃ B, New s P a B := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨T,W,hh⟩ := base s hp
  have hu (B : Nat) : ∃ n, B≤n ∧ tally (Miss s P a) a n ≤ C+(T+W) := by
    obtain ⟨n,hn,he⟩ := hc B
    have := hh.cap a n
    exact ⟨n,hn,by omega⟩
  obtain ⟨B,hb⟩ := quiet hu
  exact ⟨B,fun i hi hm => Classical.byContradiction (fun hn => hb i hi ⟨hm,hn⟩)⟩

theorem metric_iff (hp : 0<P) :
    AtQuota s P a ↔ ∃ T, Equal s s T (T+P) := by
  constructor
  · intro h
    obtain ⟨_,hh⟩ := h.new hp
    exact hh.geometry hp
  rintro ⟨T,ht⟩
  exact ⟨T-a,fun B => ⟨B,Nat.le_refl _,trimmed ht hp a B⟩⟩

theorem new_iff (hp : 0<P) :
    (∃ B, New s P a B) ↔ ∃ T, Equal s s T (T+P) :=
  ⟨fun ⟨_,h⟩ => h.geometry hp,fun h => ((metric_iff hp).mpr h).new hp⟩

end LangtonsAnt.SignTrace.Grid.Local.Quota
