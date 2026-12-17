import SignSkipPack

/-!
# Extracting an individual long return near the start of a wait

Take the last visit within W of the start, then the first subsequent
visit. If that next gap were short, the cumulative gap from the start
would lie in (W,2W]. The stable exclusion band forbids this. Thus at
most W short steps are charged before the first individual long gap.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

structure Ready (s : State) (P U W R A c : Nat) : Prop where
  core : Core s P U W
  late : U≤c
  start : R≤c
  band : Band s c W (max (2*W) A)

theorem ready (h : Stable s P) (hp : 0<P) (hc : Core s P U W) (R A : Nat) :
    ∃ c, Ready s P U W R A c := by
  obtain ⟨V,hu,hv⟩ := Pace.band h hp hc (max (2*W) A)
  exact ⟨max R V,hc,by omega,by omega,fun i j hi => hv i j (by omega)⟩

theorem advance (hs : site s i=site s t) (ht : W<t-i) :
    ∃ k m, i≤k ∧ k≤i+W ∧ i+W<m ∧ m≤t ∧
      site s k=site s i ∧ site s m=site s t ∧ Next s k m := by
  obtain ⟨k,hk,hl,he,hc⟩ := Bridge.earlier (s:=s) (p:=site s i)
    (show ∃ k, i≤k ∧ k<i+W+1 ∧ (run s k).pos=site s i from ⟨i,Nat.le_refl _,by omega,rfl⟩)
  let Q := fun m => k<m ∧ m≤t ∧ site s m=site s i
  obtain ⟨m,⟨hm,hn,hh⟩,hf⟩ := exists_first_nat Q ⟨t,by omega,Nat.le_refl _,hs.symm⟩
  have hu : i+W<m := Nat.lt_of_not_ge (fun hx => hc m hm (by omega) hh)
  refine ⟨k,m,hk,by omega,hu,hn,he,hh.trans hs,hm,he.trans hh.symm,?_⟩
  intro j hj hj' hx
  exact hf j hj' ⟨hj,by omega,hx.trans he⟩

theorem Ready.first (h : Ready s P U W R A c) (hi : c≤i)
    (hs : site s i=site s t) (ht : W<t-i) :
    ∃ k m, i≤k ∧ k≤i+W ∧ i+W<m ∧ m≤t ∧ site s m=site s t ∧ Jump s P R A (k,m) := by
  obtain ⟨k,m,hk,hl,hm,hn,hq,hh,hx⟩ := advance hs ht
  have hw : W<m-k := by
    apply Nat.lt_of_not_ge
    intro he
    have hu := h.band i m hi (by omega) (by omega) (hs.trans hh.symm)
    omega
  have ha : A<m-k := by
    apply Nat.lt_of_not_ge
    intro he
    exact (Nat.not_le_of_lt hw) (h.band k m (by omega) (by omega) (by omega) hx.same)
  have hu := h.late
  have hr := h.start
  obtain ⟨hp,hv⟩ := ends h.core (by omega) hx hw
  exact ⟨k,m,hk,hl,hm,hn,hh,hx,by dsimp;omega,ha,hp,hv⟩

theorem Ready.cover (h : Ready s P U W R A c) (b : Nat) (hi : c≤i) (ht : i≤t)
    (he : site s i=site s t) :
    ∃ ys, Pack s P R A b i t ys ∧ t-max b i≤pay b ys+W*(ys.length+1) := by
  generalize hd : t-i=n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases hu : t-i≤W
    · refine ⟨[],skip_nil ht,?_⟩
      rw [List.length_nil,Nat.zero_add,Nat.mul_one]
      omega
    obtain ⟨k,m,hk,hl,hm,hn,hq,hx⟩ := h.first hi he (by omega)
    obtain ⟨ys,hy,hp⟩ := ih (t-m) (by omega) (i:=m) (by omega) hn hq rfl
    by_cases hb : b<m
    · refine ⟨(k,m)::ys,Pack.prepend (y:=(k,m)) hy hk hb hx,?_⟩
      rw [pay_cons,List.length_cons,Nat.mul_succ W (ys.length+1)]
      dsimp only
      omega
    exact ⟨ys,hy.widen (by omega) (Nat.le_refl _),by omega⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
