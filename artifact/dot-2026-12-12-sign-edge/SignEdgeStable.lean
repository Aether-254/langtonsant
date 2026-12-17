import SignEdgeWindow

/-!
# One-way persistence at each fixed horizon suffices

An implication at late times need not assume absence of new matches.
Along each residue class a true event then persists, so equivalence
eventually follows at that horizon. No uniform cutoff is inferred.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Edge

open Bilateral Bilateral.Active Limit.Interlace Limit.Interlace.Labels

variable {s z : State} {P T U V i j a b d n m k : Nat}

def Bounded (s : State) (T P n : Nat) :=
  ∀ i j, T≤i → j-i<n → Again s i j → arc s (i+P)=arc s (j+P)

def All (s : State) (T P : Nat) :=
  ∀ i j, T≤i → Again s i j → arc s (i+P)=arc s (j+P)

theorem march {f : Nat → Prop} (h : ∀ k, T≤k → f k → f (k+P))
    (hi : T≤i) (he : f i) (hd : P∣d) : f (i+d) := by
  obtain ⟨m,rfl⟩ := hd
  induction m with
  | zero => simpa using he
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact h _ (by omega) ih

theorem stabilize {f : Nat → Prop} (h : ∀ k, T≤k → f k → f (k+P)) :
    ∃ B, ∀ i, B≤i → (f i ↔ f (i+P)) := by
  by_cases hp : 0<P
  · let R := fun r i => i%P=r ∧ ¬f i ∧ f (i+P)
    have hh (r : Nat) : ∃ B, ∀ i, B≤i → ¬R r i := by
      by_cases hc : ∃ j, T≤j ∧ j%P=r ∧ f j
      · obtain ⟨j,hj,hm,hf⟩ := hc
        refine ⟨j,?_⟩
        rintro i hi ⟨he,hn,_⟩
        have hv := march h hj hf
          (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (he.trans hm.symm)))
        rw [Nat.add_sub_cancel' hi] at hv
        exact hn hv
      refine ⟨T,?_⟩
      rintro i hi ⟨he,_,hg⟩
      exact hc ⟨i+P,by omega,by rw [Nat.add_mod_right,he],hg⟩
    obtain ⟨B,hb⟩ := Blink.union R (List.range P) hh
    refine ⟨max B T,?_⟩
    intro i hi
    exact ⟨h i (by omega),fun hf => Classical.byContradiction (fun hn =>
      hb _ (List.mem_range.mpr (Nat.mod_lt i hp)) i (by omega) ⟨rfl,hn,hf⟩)⟩
  rw [show P=0 by omega]
  exact ⟨0,fun _ _ => Iff.rfl⟩

theorem Ordered_to_bounded (h : Ordered s P n T) : Bounded s T P n := by
  intro i j hi hd he
  have ho := he.order
  obtain ⟨hx,hy⟩ := ends.mp he.same
  have ht (a b : Nat) (ha : T≤a) (hb : a≤b) (hl : b-a<n)
      (hh : node s a=node s b) : node s (a+P)=node s (b+P) := by
    have hu := h a _ ha hl
    rw [Hit,Hit,Delta.Same,Delta.Same,Nat.add_sub_cancel' hb,
      show a+P+(b-a)=b+P by omega] at hu
    exact (hu.mp hh.symm).symm
  apply ends.mpr
  rw [show i+P+1=i+1+P by omega,show j+P+1=j+1+P by omega]
  exact ⟨ht i j hi (by omega) hd hx,ht (i+1) (j+1) (by omega) (by omega) (by omega) hy⟩

theorem Bounded.hit (h : Bounded s T P n) (hi : T<i) (hd : d<n)
    (he : Hit s i d) : Hit s (i+P) d := by
  have hh := Edge.finite (U:=i+d+1) (s:=s) (z:=s) (P:=P) (T:=T) (n:=n)
    (fun a b ha _ ht hx => h a b ha ht hx) i (i+d) hi
    (by omega) (by omega) (by omega) (Eq.symm he)
  rw [Hit,Delta.Same,show i+P+d=i+d+P by omega]
  exact hh.symm

theorem stable_iff : Stable s P ↔ ∀ n, ∃ T, Bounded s T P n := by
  constructor
  · intro h n
    obtain ⟨T,ht⟩ := h n
    exact ⟨T,Ordered_to_bounded (at_start.mp ht)⟩
  intro h
  apply Local.finite.mpr
  intro d
  obtain ⟨T,ht⟩ := h (d+1)
  exact stabilize (T:=T+1) (f:=fun i => Hit s i d)
    (fun _ hi => ht.hit hi (Nat.lt_succ_self _))

end LangtonsAnt.SignTrace.Grid.Local.Edge
