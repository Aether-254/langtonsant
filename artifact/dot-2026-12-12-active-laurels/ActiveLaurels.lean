import ActiveTrigger

/-!
# Maximizing tapes and their transport

A maximizer has a positive translating period and a sample
attaining the stated ratio on one such period from the start.
The first lag need not itself be a hit.
-/
namespace LangtonsAnt.Bilateral.Active.Laurels
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t z q P R Q H L N A B C D : Nat}

def Wins (s : State) (k q Q : Nat) := ∃ P v, Maximizes s k q Q 0 P v

theorem relay (he : readColor s=readColor r) (h : Sampled (low s k) b n es) :
    Sampled (low r k) b n es := by
  refine ⟨h.1,?_⟩
  intro i hi
  obtain ⟨hb,hn,hc⟩ := h.2 i hi
  refine ⟨hb,hn,?_⟩
  apply cap_tape (s:=run s i) _ hc
  funext j
  rw [read_after,read_after,he]

theorem Wins.give (h : Wins s k q Q) (he : readColor s=readColor r) : Wins r k q Q := by
  obtain ⟨P,v,hp,hg,es,hs,hh⟩ := h
  obtain ⟨w,hw⟩ := Average.period hg he
  exact ⟨P,w,hp,hw,es,relay he hs,hh⟩

theorem from_phase (h : Maximizes s k q Q t P v) : Wins (run s t) k q Q := by
  obtain ⟨hp,hg,es,he,hh⟩ := h
  have hr : ∀ j, j<P → low s k (t+j) → low (run s t) k j := by
    intro j _ hj
    unfold low
    rw [← run_add]
    exact hj
  obtain ⟨ys,hy,hylen⟩ := Density.rebase he hr
  exact ⟨P,v,hp,suffix hg (Nat.le_refl _),ys,hy,by rwa [hylen]⟩

theorem Wins.realize (h : Wins s k q Q) (hc : Cap s k) :
    ∃ r, Model r k ∧ Wins r k q Q ∧ readColor s=readColor r := by
  obtain ⟨r,hr,he⟩ := Average.normalize hc
  exact ⟨r,hr,h.give he,he⟩

theorem Wins.small (h : Chases k q Q N L D) (hs : Wins s k q Q) : Small s N := by
  obtain ⟨P,v,hm⟩ := hs
  obtain ⟨i,_,ha⟩ := h.periodic hm
  obtain ⟨t,R,w,hf⟩ := fundamental_of hm.2.1 hm.1
  have ht := hf.entry _ _ _ hm.1 hm.2.1
  have he : t=0 := by omega
  subst t
  exact ⟨R,w,hf.pos,(reduced ha hf).2,hf.shift.drift_ne_zero hf.pos,hf.shift⟩

end LangtonsAnt.Bilateral.Active.Laurels

/-!
# Exact finite description of the complete read tapes

All nonempty bit words of length at most N suffice. This intentionally
counts duplicates, imprimitive words and even unrealizable words
before restricting to the required predicate.
-/
namespace LangtonsAnt.Bilateral.Active.Laurels
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t z q P R Q H L N A B C D : Nat}

def words : Nat → List (List Bool)
  | 0 => []
  | n+1 => words n ++ Focus.book (n+1)

theorem words_size (n : Nat) : (words n).length+2=2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words,List.length_append,Focus.book_length,Nat.pow_succ 2 (n+1)]
    omega

theorem included {xs : List Bool} (hx : 0<xs.length) (hl : xs.length≤N) :
    xs ∈ words N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [words,List.mem_append]
    by_cases he : xs.length≤N
    · exact Or.inl (ih he)
    · right
      rw [← show xs.length=N+1 by omega]
      exact Focus.entry xs

def loop (xs : List Bool) (j : Nat) := xs[j%xs.length]?.getD false

theorem loop_eq (hg : HighwayFrom s 0 P v) (hp : 0<P) :
    loop (Focus.tape P s)=readColor s := by
  have hx : ∀ j m, readColor s (j+P*m)=readColor s j := by
    intro j m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,hg.reads_periodic (Nat.zero_le _)]
      exact ih
  funext j
  have hm : j%P<P := Nat.mod_lt j hp
  have he := hx (j%P) (j/P)
  rw [Nat.mod_add_div] at he
  simp only [loop,Focus.tape,List.length_map,List.length_range,
    List.getElem?_map,List.getElem?_range hm,Option.map_some,Option.getD_some]
  exact he.symm

theorem coded (h : Small s N) : readColor s ∈ (words N).map loop := by
  obtain ⟨P,v,hp,hn,_,hg⟩ := h
  refine List.mem_map.mpr ⟨Focus.tape P s,?_,loop_eq hg hp⟩
  exact included (by simpa only [Focus.tape,List.length_map,List.length_range] using hp)
    (by simpa only [Focus.tape,List.length_map,List.length_range] using hn)

end LangtonsAnt.Bilateral.Active.Laurels

/-!
# A finite roster with both inclusions

The roster is not assumed decidable; the predicate uses an actual
state, complete tape equality, and an attaining period sample.
-/
namespace LangtonsAnt.Bilateral.Active.Laurels
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t z q P R Q H L N A B C D : Nat}

def Rostered (k q Q : Nat) (xs : List (Nat → Bool)) :=
  ∀ s, readColor s ∈ xs ↔ Wins s k q Q

theorem cover (h : Chases k q Q N L D) :
    ∃ xs, Rostered k q Q xs ∧ xs.length+2≤2^(N+1) := by
  classical
  let ok := fun y => ∃ s, readColor s=y ∧ Wins s k q Q
  let ys := (words N).map loop
  let f := fun y => decide (ok y)
  refine ⟨ys.filter f,?_,?_⟩
  · intro s
    rw [List.mem_filter]
    constructor
    · rintro ⟨_,he⟩
      change decide (ok (readColor s)) = true at he
      obtain ⟨r,hr,hw⟩ := of_decide_eq_true he
      exact hw.give hr
    · intro hs
      have he : ok (readColor s) := ⟨s,rfl,hs⟩
      exact ⟨coded (Wins.small h hs),decide_eq_true he⟩
  · have hl := List.length_filter_le f ys
    have hn : ys.length+2=2^(N+1) := by
      unfold ys
      rw [List.length_map,words_size]
    omega

theorem dictionary (h : Best k z P) (g : Best (k+1) q Q) (hl : z*Q<q*P) :
    ∃ N L xs, Chases (k+1) q Q N L ((Q+1)*P) ∧
      Rostered (k+1) q Q xs ∧ xs.length+2≤2^(N+1) := by
  obtain ⟨N,L,hc⟩ := chase h g hl
  obtain ⟨xs,hs,hx⟩ := cover hc
  exact ⟨N,L,xs,hc,hs,hx⟩

end LangtonsAnt.Bilateral.Active.Laurels

/-!
# Realized labels at low maximizing phases

One representative per eligible roster item suffices. Every
representative has finite support, starts north at the origin,
and retains no ink outside its own entire future.
-/
namespace LangtonsAnt.Bilateral.Active.Laurels
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Labels Window Uniform Average Optimum Trigger

variable {s r : State} {v w : Point} {es : List Nat}
  {k i b n t z q P R Q H L N A B C D : Nat}

def Real (k q Q : Nat) (rs : List State) :=
  ∀ r ∈ rs, Model r k ∧ Wins r k q Q

theorem assemble (k q Q : Nat) (xs : List (Nat → Bool)) :
    ∃ rs, Real k q Q rs ∧ rs.length≤xs.length ∧
      ∀ s, Cap s k → Wins s k q Q → readColor s ∈ xs → readColor s ∈ rs.map readColor := by
  induction xs with
  | nil => exact ⟨[],by simp [Real],Nat.le_refl _,by simp⟩
  | cons y xs ih =>
    obtain ⟨rs,hr,hl,hh⟩ := ih
    by_cases he : ∃ s, Cap s k ∧ Wins s k q Q ∧ readColor s=y
    · obtain ⟨s,hc,hs,hy⟩ := he
      obtain ⟨r,hm,hw,hg⟩ := hs.realize hc
      refine ⟨r::rs,?_,by simpa only [List.length_cons] using Nat.succ_le_succ hl,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨hm,hw⟩
        · exact hr _ hz
      intro a ha hb hx
      rw [List.map_cons,List.mem_cons]
      rcases List.mem_cons.mp hx with hx|hx
      · exact Or.inl (hx.trans (hy.symm.trans hg))
      · exact Or.inr (hh a ha hb hx)
    · refine ⟨rs,hr,by rw [List.length_cons];omega,?_⟩
      intro s hc hw hs
      exact hh s hc hw ((List.mem_cons.mp hs).resolve_left (fun h => he ⟨s,hc,hw,h⟩))

theorem names (h : Chases k q Q N L D) :
    ∃ rs, Real k q Q rs ∧ rs.length+2≤2^(N+1) ∧
      ∀ s, readColor s ∈ rs.map readColor ↔ Cap s k ∧ Wins s k q Q := by
  obtain ⟨xs,hx,hl⟩ := cover h
  obtain ⟨rs,hr,hm,hh⟩ := assemble k q Q xs
  refine ⟨rs,hr,by omega,?_⟩
  intro s
  constructor
  · intro hs
    obtain ⟨r,ha,he⟩ := List.mem_map.mp hs
    obtain ⟨hf,hg⟩ := hr r ha
    exact ⟨cap_tape he hf.cap,hg.give he⟩
  · rintro ⟨hc,hs⟩
    exact hh s hc hs ((hx s).mpr hs)

end LangtonsAnt.Bilateral.Active.Laurels
