import SignPaceScale

/-!
# A common cutoff characterizes physical translation

Local bounds use a horizon-dependent cutoff. Reversing those quantifiers
is equivalent to physical translation under positive metric stability
and finite active supply. No period-104 classification is required.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Pace

open Bilateral Bilateral.Active Price

variable {s z : State} {P T U W A R a b i j m n t K : Nat} {xs : List Nat}

def Steady (s : State) (W : Nat) :=
  ∃ R, ∀ a b t, R≤a → a≤b → b≤t → t-b≤(W+1)*bill s a b t+W

def Bounded (s : State) (W : Nat) :=
  ∃ R, ∀ i j, R≤i → i≤j → site s i=site s j → j-i≤W

theorem steady_iff : Steady s W ↔ Bounded s W := by
  constructor
  · rintro ⟨R,hr⟩
    refine ⟨R,?_⟩
    intro i j hi hj he
    have hh := hr i i j hi (Nat.le_refl _) hj
    have hb := (empty_iff (s:=s) (Nat.le_refl i) hj).mpr ⟨i,Nat.le_refl _,Nat.le_refl _,he⟩
    simpa [hb] using hh
  rintro ⟨R,hr⟩
  refine ⟨R,?_⟩
  intro a b t ha hb ht
  have hh : Band s R W (t-a) := fun i j hi hj _ => hr i j hi hj
  exact hh.bill ha hb ht (Nat.le_refl _)

theorem positive {v : Point} (hh : HighwayFrom s T P v) (hp : 0<P)
    (hc : Core s P U W) : Steady s W := by
  apply steady_iff.mpr
  refine ⟨T,?_⟩
  intro i j hi hj he
  have hu : ∀ k, T≤k → (Hit s k (j-i) ↔ Hit s (k+P) (j-i)) :=
    fun k hk => at_start.mp (strips.mp (physical hh) (j-i+1)) k _ hk (by omega)
  by_cases hd : 0<j-i
  · apply hc.bound (i%P) (j-i)
    apply (line hp hd hu hi).mp
    rw [Hit,Delta.Same,Nat.add_sub_cancel' hj]
    exact he.symm
  omega

theorem negative (hs : Supply s) (h : Stable s P) (hp : 0<P)
    (hn : ¬∃ T v, HighwayFrom s T P v) (W B : Nat) :
    ∃ a t, B≤a ∧ B<t-a ∧ Cheap s W a a t ∧ bill s a a t=0 ∧ Split s P a t := by
  obtain ⟨i,j,hi,hj,he,_,_⟩ := long_split h hp (Bridge.supply.mp hs) hn (max W B)
  have ho := he.order
  have hh := (empty_iff (s:=s) (Nat.le_refl i) (Nat.le_of_lt ho)).mpr
    ⟨i,Nat.le_refl _,Nat.le_refl _,he.same⟩
  exact ⟨i,j,by omega,by omega,⟨Nat.le_refl _,by omega,by rw [hh,Nat.mul_zero];omega⟩,hh,he⟩

theorem implies (hs : Supply s) (h : Stable s P) (hp : 0<P) (hh : Steady s W) :
    ∃ T v, HighwayFrom s T P v := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨R,hr⟩ := hh
  obtain ⟨a,t,ha,_,⟨hb,ht,he⟩,_,_⟩ := negative hs h hp hn W R
  exact (Nat.not_le_of_lt he) (hr a a t ha hb ht)

theorem test (hs : Supply s) (hp : 0<P) :
    (∃ T v, HighwayFrom s T P v) ↔ Stable s P ∧ ∃ W, Steady s W := by
  constructor
  · rintro ⟨T,v,hh⟩
    have h := from_full (physical hh)
    obtain ⟨U,W,hc⟩ := core h hp
    exact ⟨h,W,positive hh hp hc⟩
  rintro ⟨h,_,hh⟩
  exact implies hs h hp hh

theorem common (hs : Supply s) (h : Stable s P) (hp : 0<P) :
    ∃ W, Firm s W ∧ (Steady s W ↔ ∃ T v, HighwayFrom s T P v) ∧
      (∀ z, Cluster s z → Ceiling z W ∧ Burst z) := by
  obtain ⟨U,W,hc⟩ := core h hp
  refine ⟨W,firm h hp hc,
    ⟨implies hs h hp,fun ⟨_,_,hh⟩ => positive hh hp hc⟩,?_⟩
  intro z hz
  have he := ceiling h hp hc hz
  exact ⟨he,he.burst⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Pace
