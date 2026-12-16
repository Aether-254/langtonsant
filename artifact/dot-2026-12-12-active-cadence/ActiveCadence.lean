import ActiveSingleton
import ActiveDensity

/-!
# A low translating phase carries one physical countdown

The active set counts the head at that time when black. Reads before
the only black site's first contact agree with those of the north-
facing blank origin. The site itself is tracked in physical space.
-/
namespace LangtonsAnt.Bilateral.Active.Cadence
open Trim Debit Focus Compact Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j k d l n t P T : Nat}

def Starts (s : State) (p : Point) (t : Nat) :=
  (run s t).pos=p ∧ ∀ i, i<t → (run s i).pos≠p

theorem Starts.unique (h : Starts s p t) (g : Starts s p j) : t=j := by
  have h₀ : ¬t<j := fun hn => g.2 _ hn h.1
  have h₁ : ¬j<t := fun hn => h.2 _ hn g.1
  omega

theorem Starts.delay (h : Starts s p t) (hd : d<t) :
    Starts (run s d) p (t-d) ∧ (run s d).board p=s.board p := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← run_add,Nat.add_sub_of_le (Nat.le_of_lt hd)]
    exact h.1
  · intro i hi
    rw [← run_add]
    exact h.2 _ (by omega)
  · exact board_unchanged_of_avoids _ _ _ (fun i hi => h.2 i (by omega))

structure Countdown (s : State) (p : Point) (t : Nat) : Prop where
  one : Stock s [p]
  touch : Starts s p t
  blank : ∀ i, i<t → readColor s i=readColor LangtonsAnt.blank i

theorem clock (h : Translates s 0) (hc : Cap s 1) :
    ∃ p q t P v, Countdown s p t ∧ p=absolute s q ∧ Singleton.Screen q P v t := by
  obtain ⟨P,v,hP,_,hh⟩ := h
  obtain ⟨_,_,q,t,hx,hy,_,hg⟩ := Singleton.required hP hh hc
  refine ⟨_,q,t,P,_,⟨hx,⟨?_,?_⟩,?_⟩,rfl,hg⟩
  · rw [at_step s t,(hy t).1,hg.site]
  · intro i hi he
    rw [at_step s i,(hy i).1] at he
    have he' := (world_iso s.dir s.pos).injects he
    exact hg.cut.other (visit_iff.mpr ⟨i,hi,he'.trans hg.site.symm⟩)
  · intro i hi
    have hh : readColor (north s) i=readColor s i := normalize_readColor _ _ _ _
    exact hh.symm.trans ((hy.read i).trans (hg.cut.reads i hi).symm)

theorem same_site (h : Countdown s p t) (hd : d<t) (g : Countdown (run s d) q j) :
    q=p ∧ j=t-d := by
  obtain ⟨hx,hb⟩ := h.touch.delay hd
  have hu := (h.one.mem p).mp (List.mem_singleton.mpr rfl)
  have hf : Used (run s d) p := ⟨⟨_,hx.1⟩,hb.trans hu.2⟩
  have he := List.mem_singleton.mp ((g.one.mem p).mpr hf)
  subst q
  exact ⟨rfl,g.touch.unique hx⟩

end LangtonsAnt.Bilateral.Active.Cadence

/-!
# A finite early proof obligation and a finite blank marker suffice

The first condition asks only about positive first visits before T;
the origin is excluded by the white-head result. The marker condition
compares the fixed first T blank reads with shifts 1 through T.
-/
namespace LangtonsAnt.Bilateral.Active.Cadence
open Trim Debit Focus Compact Onset Onset.Cost

variable {s r : State} {p q v : Point} {i j k d l n t P T : Nat}

def Cleared (T : Nat) :=
  ∀ i, 0<i → i<T → FirstVisitAt blank i →
    EventuallyStandard (singleBlack (run blank i).pos)

def Marker (T : Nat) :=
  ∀ d, 0<d → d≤T → ∃ j, j<T ∧ readColor blank j≠readColor blank (d+j)

structure Test (T : Nat) : Prop where
  positive : 0<T
  cleared : Cleared T
  marker : Marker T

theorem enough (h : Cleared T) (hg : Singleton.Screen q P v t) : T≤t := by
  apply Nat.le_of_not_gt
  intro ht
  have he : (run blank t).pos=q := of_decide_eq_true hg.blank.1
  have hf : FirstVisitAt blank t := by
    intro i hi hx
    have hz : (run blank i).pos≠q := of_decide_eq_false (hg.blank.2 i hi)
    exact hz (hx.trans he)
  have hh := h t hg.late ht hf
  rw [he] at hh
  exact hg.nonstandard hh

theorem waiting (hc : Cleared T) (h : Translates s 0) (hg : Cap s 1) :
    ∃ p t, T≤t ∧ Countdown s p t := by
  obtain ⟨p,_,t,_,_,hh,_,hx⟩ := clock h hg
  exact ⟨p,t,enough hc hx,hh⟩

theorem separated (hc : Test T) (h : Translates s 0) (hg : Cap s 1)
    (hd : 0<d) (hh : Cap (run s d) 1) : T+1≤d := by
  apply Nat.le_of_not_gt
  intro hn
  have hl : d≤T := by omega
  obtain ⟨p,t,ht,hp⟩ := waiting hc.cleared h hg
  obtain ⟨P,v,hP,hv,hhw⟩ := h
  have hm : Translates (run s d) 0 := ⟨P,v,hP,hv,suffix hhw (Nat.zero_le d)⟩
  obtain ⟨q,j,hj,hq⟩ := waiting hc.cleared hm hh
  have hn' : d≠t := by
    intro he
    subst d
    have hw := Singleton.pale hm hh
    have hb := (hp.one.mem p).mp (List.mem_singleton.mpr rfl)
    have hf := board_unchanged_of_avoids s p t hp.touch.2
    rw [hp.touch.1,hf,hb.2] at hw
    contradiction
  obtain ⟨_,he⟩ := same_site hp (by omega : d<t) hq
  obtain ⟨i,hi,hn⟩ := hc.marker d hd hl
  apply hn
  exact (hq.blank i (by omega)).symm.trans
    ((read_after s d i).trans (hp.blank _ (by omega)))

theorem spacing (hc : Test T) (h : Translates s t) (hi : t≤i) (hj : i<j)
    (h₀ : Cap (run s i) 1) (h₁ : Cap (run s j) 1) : i+(T+1)≤j := by
  obtain ⟨P,v,hP,hv,hh⟩ := h
  have hs : Translates (run s i) 0 := ⟨P,v,hP,hv,suffix hh hi⟩
  have hf : Cap (run (run s i) (j-i)) 1 := by
    rwa [← run_add,Nat.add_sub_of_le (Nat.le_of_lt hj)]
  have := separated hc hs h₀ (by omega : 0<j-i) hf
  omega

end LangtonsAnt.Bilateral.Active.Cadence

/-!
# Uniform rates over sliding intervals

Thin allows an additive constant depending on the source. Upper
captures upper Banach density ≤1/D without rounding it down to the
nearest reciprocal of an integer: for every H, eventually all
long windows satisfy H·D·z ≤ (H+1)·length.
-/
namespace LangtonsAnt.Bilateral.Active.Cadence
open Roster Surplus Density
open Trim Debit Focus Compact Onset Onset.Cost

variable {E : Nat → Prop} {D H R : Nat}
variable {s r : State} {p q v : Point} {i j k d l n t P T : Nat}

def Thin (E : Nat → Prop) (D : Nat) :=
  ∃ C : Nat, ∀ b n es, Sampled E b n es → D*es.length≤n+C

def Upper (E : Nat → Prop) (D : Nat) :=
  ∀ H : Nat, ∃ L : Nat, ∀ b n es, L≤n → Sampled E b n es → H*D*es.length≤(H+1)*n

theorem quota (hd : 0<D) (ht : ∀ i j, T≤i → i<j → E i → E j → i+D≤j) : Thin E D := by
  refine ⟨D*(T+1),?_⟩
  intro b n es he
  let tag := fun i => if i<T then i else T+(i-b)/D
  have strict (i j : Nat) (hi : i ∈ es) (hj : j ∈ es) (hlt : i<j) :
      tag i<tag j := by
    obtain ⟨hb,_,hp⟩ := he.2 _ hi
    obtain ⟨_,_,hq⟩ := he.2 _ hj
    unfold tag
    by_cases hh : i<T
    · rw [ite_eq_left hh]
      split
      · exact hlt
      · exact Nat.lt_of_lt_of_le hh (Nat.le_add_right _ _)
    · have hg := ht i j (by omega) hlt hp hq
      rw [ite_eq_right hh,ite_eq_right (by omega : ¬j<T)]
      have hx := Nat.div_le_div_right (c:=D) (by omega : i-b+D≤j-b)
      rw [Nat.add_div_right _ hd] at hx
      omega
  have hu : (es.map tag).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ he.1
    intro i j hi hj hne hEq
    by_cases hlt : i<j
    · exact Nat.ne_of_lt (strict i j hi hj hlt) hEq
    · exact Nat.ne_of_lt (strict j i hj hi (by omega)) hEq.symm
  have hs : es.map tag ⊆ List.range (T+1+n/D) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    obtain ⟨_,hn,_⟩ := he.2 _ hi
    have hc := Nat.div_le_div_right (c:=D) (by omega : i-b≤n)
    apply List.mem_range.mpr
    unfold tag
    split
    · exact Nat.lt_of_lt_of_le (by omega : i<T+1) (Nat.le_add_right _ _)
    · omega
  have hl := hu.length_le_of_subset hs
  rw [List.length_map,List.length_range] at hl
  have h₀ := Nat.mul_le_mul_left D hl
  rw [Nat.mul_add] at h₀
  have h₁ := Nat.mul_div_le n D
  have h₂ : D*es.length≤n+D*(T+1) := by omega
  exact h₂

theorem one (h : Test D) (s : State) : Thin (low s 1) (D+1) := by
  by_cases hm : Moves s
  · obtain ⟨t,ht⟩ := hm
    exact quota (T:=t) (Nat.succ_pos D) (fun _ _ hi hj => spacing h ht hi hj)
  · obtain ⟨t,ht⟩ := Sparse.cap_one hm
    exact quota (T:=t) (Nat.succ_pos D) (fun i _ hi _ hc _ => False.elim (ht i hi hc))

theorem prevents (h : Thin E D) (hG : ∀ N, Good E (H*D) H 0 N) : False := by
  obtain ⟨C,hC⟩ := h
  let N := H*C+1
  obtain ⟨es,he,hg⟩ := hG N N (Nat.succ_pos _) (Nat.le_refl _)
  have hm := Nat.mul_le_mul_left H (hC _ _ _ he)
  rw [Nat.mul_add] at hm
  rw [Nat.succ_mul,Nat.mul_assoc H D es.length] at hg
  unfold N at hm hg
  omega

theorem inverse (h : ¬Moves s) (hy : ∀ r, Thin (low r k) D) (H : Nat) :
    ¬Excess (low s (k+1)) (H*D) H := by
  intro hx
  obtain ⟨c,hc⟩ := Surplus.select hx
  exact prevents (hy c.core) (projects h hc)

theorem inherit_rate (h : ¬Moves s) (hy : ∀ r, Thin (low r k) D) :
    Upper (low s (k+1)) D := by
  intro H
  have hi := inverse h hy (2*H)
  apply Classical.byContradiction
  intro he
  apply hi
  intro C
  apply Classical.byContradiction
  intro hf
  apply he
  refine ⟨C,?_⟩
  intro b n es hn hs
  have hh : 2*H*D*es.length≤(2*H+1)*n+C :=
    Nat.le_of_not_gt (fun hg => hf ⟨b,n,es,hs,hg⟩)
  rw [Nat.succ_mul (2*H) n, Nat.mul_assoc 2 H D,
    Nat.mul_assoc 2 (H*D) es.length,Nat.mul_assoc 2 H n] at hh
  rw [Nat.succ_mul]
  omega

theorem two (h : ¬Moves s) (hc : Test T) : Upper (low s 2) (T+1) :=
  inherit_rate h (one hc)

end LangtonsAnt.Bilateral.Active.Cadence

/-!
# A sharp reduction to early nonstandard singleton exceptions

The full early hypothesis is not used by any of the preceding
relative-rate results.
-/
namespace LangtonsAnt.Bilateral.Active.Cadence
open Roster Surplus Density
open Trim Debit Focus Compact Onset Onset.Cost

variable {E : Nat → Prop} {D H R : Nat}
variable {s r : State} {p q v : Point} {i j k d l n t P T : Nat}

theorem example_iff : Example 1 ↔
    ∃ p t P v, Singleton.Screen p P v t ∧ HighwayFrom (singleBlack p) 0 P v := by
  constructor
  · rintro ⟨s,xs,_,_,_,_,hx,hl,P,v,hP,_,hh⟩
    have hc : Cap s 1 := ⟨xs,hl,fun p => (hx.mem p).mpr⟩
    obtain ⟨_,_,p,t,_,_,hg,he⟩ := Singleton.required hP hh hc
    exact ⟨p,t,P,_,he,hg⟩
  · rintro ⟨p,t,P,v,he,hh⟩
    refine ⟨singleBlack p,[p],rfl,rfl,singleBlack_finite p,?_,he.stock,
      Nat.le_refl _,P,v,he.positive,he.drift,hh⟩
    intro q hq
    exact ((he.stock.mem q).mp (List.mem_singleton.mpr (of_decide_eq_true hq))).1

theorem exception (h : ¬Moves s) (hp : ¬ZeroDensity (low s 2)) :
    ∃ p t P v, Singleton.Screen p P v t ∧ HighwayFrom (singleBlack p) 0 P v :=
  example_iff.mp (Density.strict (m:=1) h hp)

theorem cleared (h : ¬Moves s) (hc : Cleared 13952) : ZeroDensity (low s 2) := by
  apply Classical.byContradiction
  intro hp
  obtain ⟨_,_,_,_,he,_⟩ := exception h hp
  exact Nat.not_le_of_lt he.early (enough hc he)

theorem floor (h : ¬Moves s) (hk : k<11) (hf : Floor (k+1)) :
    ZeroDensity (low s (k+1)) := by
  apply Density.obstruction h
  rintro ⟨r,xs,_,_,hr,_,hx,hl,ht⟩
  have he : EventuallyStandard r :=
    Classical.byContradiction (fun hn => by have := hf r xs ⟨hr,hn⟩ hx;omega)
  have hc : Cap r k := ⟨xs,hl,fun p => (hx.mem p).mpr⟩
  exact Nat.not_le_of_lt hk (Singleton.standard_floor ht he hc)

end LangtonsAnt.Bilateral.Active.Cadence
