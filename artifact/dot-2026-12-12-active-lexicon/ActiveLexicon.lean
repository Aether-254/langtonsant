import ActiveSight

/-!
# Representing whole all-low tapes with finite normalized models

A bound on the first B bits already identifies a complete tape
among all globally all-low sources, including infinite ones.
-/
namespace LangtonsAnt.Bilateral.Active.Lexicon
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Plateau Sentry Sight

variable {s r u : State} {rs us : List State} {f : Nat → Bool}
  {b i j n t B H K L M N S W : Nat}

def Example (K N L : Nat) (s : State) :=
  Average.Model s K ∧ Forever s K 0 ∧ Trigger.At s N L

theorem tail (h : Forever s K 0) (b : Nat) : Forever (run s b) K 0 := by
  intro i _
  unfold low
  rw [← run_add]
  exact h (b+i) (Nat.zero_le _)

theorem relay (h : Forever s K 0) (he : readColor s=readColor r) : Forever r K 0 :=
  fun i hi => cap_tape (shift_tape he i) (h i hi)

theorem model (h : Rule K N L H W S B M rs) (hs : Forever s K 0) :
    ∃ r, Example K N L r ∧ readColor s=readColor r := by
  obtain ⟨r,hr,he⟩ := Average.normalize (s:=s) (hs 0 (Nat.zero_le _))
  have hf := relay hs he
  have hh := h.menu.2.2.2 r 0
  have ha := (hh.2 (hh.1.mpr hf)).1
  rw [Nat.zero_add] at ha
  exact ⟨r,⟨hr,hf,ha⟩,he⟩

def Identifies (K B : Nat) :=
  ∀ s r, Forever s K 0 → Forever r K 0 → Prefix s r B → readColor s=readColor r

theorem identifies (h : Rule K N L H W S B M rs) : Identifies K B :=
  fun _ _ hs hr he => Sentry.unique (h.charge _ hr) he hs h.room

end LangtonsAnt.Bilateral.Active.Lexicon

/-!
# A finite list of at most one representative per available stem

Inspect a finite collection of B-bit words existentially. There
is no assumption of decidability of global all-low realization.
-/
namespace LangtonsAnt.Bilateral.Active.Lexicon
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Plateau Sentry Sight

variable {s r u : State} {rs us : List State} {f : Nat → Bool}
  {b i j n t B H K L M N S W : Nat}

def Represents (K N L : Nat) (us : List State) :=
  (∀ u ∈ us, Example K N L u) ∧
    ∀ s, Forever s K 0 → ∃ u ∈ us, readColor s=readColor u

theorem select (h : Rule K N L H W S B M rs) (ws : List (List Bool)) :
    ∃ us : List State, us.length≤ws.length ∧
      (∀ u ∈ us, Example K N L u) ∧
      ∀ s, Forever s K 0 → Focus.tape B s ∈ ws → ∃ u ∈ us, readColor s=readColor u := by
  induction ws with
  | nil => exact ⟨[],Nat.le_refl _,by simp,by simp⟩
  | cons w ws ih =>
    obtain ⟨us,hl,hu,hf⟩ := ih
    by_cases ht : ∃ r, Forever r K 0 ∧ Focus.tape B r=w
    · obtain ⟨r,hr,he⟩ := ht
      obtain ⟨a,ha,hg⟩ := model h hr
      refine ⟨a::us,by simpa only [List.length_cons] using Nat.succ_le_succ hl,?_,?_⟩
      · intro u hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact ha
        · exact hu _ hm
      intro s hs hm
      rcases List.mem_cons.mp hm with hm|hm
      · have hp := Prefix.from_tapes (hm.trans he.symm)
        exact ⟨a,List.mem_cons_self,(identifies h s r hs hr hp).trans hg⟩
      · obtain ⟨u,hm,hx⟩ := hf s hs hm
        exact ⟨u,List.mem_cons_of_mem _ hm,hx⟩
    · refine ⟨us,by rw [List.length_cons];omega,hu,?_⟩
      intro s hs hm
      exact hf s hs ((List.mem_cons.mp hm).resolve_left (fun he => ht ⟨s,hs,he⟩))

theorem roster (h : Rule K N L H W S B M rs) :
    ∃ us, Represents K N L us ∧ us.length≤2^B := by
  obtain ⟨us,hl,hu,hr⟩ := Lexicon.select h (Focus.book B)
  rw [Focus.book_length] at hl
  refine ⟨us,⟨hu,?_⟩,hl⟩
  intro s hs
  apply hr s hs
  have he := Focus.entry (Focus.tape B s)
  have hn : (Focus.tape B s).length=B := by rw [Focus.tape,List.length_map,List.length_range]
  rwa [hn] at he

end LangtonsAnt.Bilateral.Active.Lexicon

/-!
# A dictionary of observed bit blocks

The supplied function f is an arbitrary binary word or stream.
Only its first n bits enter the finite test; it is not assumed
to be realizable by an ant.
-/
namespace LangtonsAnt.Bilateral.Active.Lexicon
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Plateau Sentry Sight

variable {s r u : State} {rs us : List State} {f : Nat → Bool}
  {b i j n t B H K L M N S W : Nat}

def segment (f : Nat → Bool) (b n : Nat) :=
  (List.range n).map (fun j => f (b+j))

def Spells (f : Nat → Bool) (b n : Nat) (s : State) :=
  ∀ i, i<n → f (b+i)=readColor s i

def Book (K B : Nat) (ws : List (List Bool)) :=
  ∀ f b, segment f b (B+1) ∈ ws ↔ ∃ s, Forever s K 0 ∧ Spells f b (B+1) s

def Legal (ws : List (List Bool)) (B n : Nat) (f : Nat → Bool) :=
  ∀ j, j+(B+1)≤n → segment f j (B+1) ∈ ws

theorem spells_iff : Spells f b n s ↔ segment f b n=Focus.tape n s := by
  unfold segment Focus.tape
  rw [List.map_inj_left]
  exact ⟨fun h i hi => h i (List.mem_range.mp hi),
    fun h i hi => h i (List.mem_range.mpr hi)⟩

theorem book (h : Represents K N L us) (B : Nat) :
    Book K B (us.map (Focus.tape (B+1))) := by
  intro f b
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u,(h.1 u hu).2.1,spells_iff.mpr he.symm⟩
  · rintro ⟨s,hs,he⟩
    obtain ⟨u,hu,hx⟩ := h.2 s hs
    exact ⟨u,hu,((spells_iff.mp he).trans (Prefix.of_eq hx _).tapes).symm⟩

end LangtonsAnt.Bilateral.Active.Lexicon

/-!
# Shift consistency uses exactly B shared reads

At t≥B compare the shifted first model against the candidate
for the window [t−B,t+1), even at t=B and at t=n−1.
-/
namespace LangtonsAnt.Bilateral.Active.Lexicon
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Plateau Sentry Sight

variable {s r u : State} {rs us : List State} {f : Nat → Bool}
  {b i j n t B H K L M N S W : Nat}
variable {ws : List (List Bool)}

theorem chain (hid : Identifies K B) (hb : Book K B ws)
    (hl : Legal ws B n f) (hr : Forever r K 0) (he : Spells f 0 B r) :
    Spells f 0 n r := by
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t<B
    · exact he t h
    let j := t-B
    obtain ⟨u,hu,hx⟩ := (hb f j).mp (hl j (by unfold j;omega))
    have hp : Prefix (run r j) u B := by
      intro i hi
      have hh := ih (j+i) (by unfold j;omega) (by unfold j;omega)
      rw [Nat.zero_add] at hh
      rw [read_after,← hh]
      exact hx i (by omega)
    have eq := hid _ _ (tail hr j) hu hp
    have hg := hx B (Nat.lt_succ_self _)
    rw [← eq,read_after,show j+B=t by unfold j;omega] at hg
    rwa [Nat.zero_add]

theorem follows (hb : Book K B ws) (hr : Forever r K 0) (he : Spells f 0 n r) :
    Legal ws B n f := by
  intro j hj
  refine (hb f j).mpr ⟨run r j,tail hr j,?_⟩
  intro i hi
  rw [read_after]
  have hx := he (j+i) (by omega)
  rwa [Nat.zero_add] at hx

theorem same (hid : Identifies K B) (hn : B≤n)
    (hs : Forever s K 0) (hr : Forever r K 0)
    (ha : Spells f 0 n s) (hc : Spells f 0 n r) : readColor s=readColor r := by
  apply hid s r hs hr
  intro i hi
  exact (ha i (by omega)).symm.trans (hc i (by omega))

end LangtonsAnt.Bilateral.Active.Lexicon

/-!
# The finite-word test

Long inputs use only full windows. For n≤B test membership
among the length-n prefixes of listed words instead.
-/
namespace LangtonsAnt.Bilateral.Active.Lexicon
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Plateau Sentry Sight

variable {s r u : State} {rs us : List State} {f : Nat → Bool}
  {b i j n t B H K L M N S W : Nat}
variable {ws : List (List Bool)}

theorem long_iff (hid : Identifies K B) (hb : Book K B ws) (hn : B+1≤n) :
    Legal ws B n f ↔ ∃ s, Forever s K 0 ∧ Spells f 0 n s := by
  constructor
  · intro hl
    obtain ⟨r,hr,he⟩ := (hb f 0).mp (hl 0 (by omega))
    exact ⟨r,hr,chain hid hb hl hr (fun i hi => he i (by omega))⟩
  · rintro ⟨s,hs,he⟩
    exact follows hb hs he

def Accept (ws : List (List Bool)) (B n : Nat) (f : Nat → Bool) :=
  if n≤B then ∃ w ∈ ws, w.take n=segment f 0 n else Legal ws B n f

theorem trim (s : State) (hn : n≤B) :
    (Focus.tape (B+1) s).take n=Focus.tape n s := by
  unfold Focus.tape
  rw [← List.map_take,List.take_range,Nat.min_eq_left (by omega : n≤B+1)]

theorem accept_iff (hid : Identifies K B) (h : Represents K N L us) :
    Accept (us.map (Focus.tape (B+1))) B n f ↔ ∃ s, Forever s K 0 ∧ Spells f 0 n s := by
  unfold Accept
  split
  next hn =>
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
      rw [trim s hn] at he
      exact ⟨s,(h.1 s hs).2.1,spells_iff.mpr he.symm⟩
    · rintro ⟨s,hs,he⟩
      obtain ⟨u,hu,hx⟩ := h.2 s hs
      exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,
        (trim u hn).trans (((spells_iff.mp he).trans (Prefix.of_eq hx _).tapes).symm)⟩
  next hn => exact long_iff hid (book h B) (by omega)

end LangtonsAnt.Bilateral.Active.Lexicon

/-!
# The one-sided infinite test

All prefixes use the same first candidate, not a choice of
unrelated finite realizing sources.
-/
namespace LangtonsAnt.Bilateral.Active.Lexicon
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Plateau Sentry Sight

variable {s r u : State} {rs us : List State} {f : Nat → Bool}
  {b i j n t B H K L M N S W : Nat}
variable {ws : List (List Bool)}

theorem stream_iff (hid : Identifies K B) (hb : Book K B ws) :
    (∀ j, segment f j (B+1) ∈ ws) ↔ ∃ s, Forever s K 0 ∧ f=readColor s := by
  constructor
  · intro hl
    obtain ⟨r,hr,he⟩ := (hb f 0).mp (hl 0)
    refine ⟨r,hr,?_⟩
    funext i
    have ha : Legal ws B (i+1) f := fun j _ => hl j
    have hx := chain hid hb ha hr (fun j hj => he j (by omega)) i (by omega)
    rwa [Nat.zero_add] at hx
  · rintro ⟨s,hs,rfl⟩ j
    refine (hb _ j).mpr ⟨run s j,tail hs j,?_⟩
    intro i _
    rw [read_after]

end LangtonsAnt.Bilateral.Active.Lexicon

/-!
# A bounded finite dictionary at the first saturated cap

The same fixed roster represents every accepted input.
-/
namespace LangtonsAnt.Bilateral.Active.Lexicon
open Trim Debit Focus Compact Onset Onset.Cost
open Roster Surplus Window Visible Plateau Sentry Sight

variable {s r u : State} {rs us : List State} {f : Nat → Bool}
  {b i j n t B H K L M N S W : Nat}
variable {ws : List (List Bool)}

theorem dictionary (hf : Threshold.First K) :
    ∃ B N L, ∃ us : List State, ∃ ws : List (List Bool), 0<B ∧ ws=us.map (Focus.tape (B+1)) ∧ ws.length≤2^B ∧
      Represents K N L us ∧ Identifies K B ∧ Book K B ws ∧
      (∀ n f, Accept ws B n f ↔ ∃ s, Forever s K 0 ∧ Spells f 0 n s) ∧
      (∀ f, (∀ j, segment f j (B+1) ∈ ws) ↔ ∃ s, Forever s K 0 ∧ f=readColor s) := by
  obtain ⟨N,L,H,W,S,B,M,rs,h⟩ := Sight.setup hf
  obtain ⟨us,hu,hl⟩ := roster h
  have hid := identifies h
  have hb := book hu B
  have hpos := h.positive
  have hr := h.room
  exact ⟨B,N,L,us,_,by omega,rfl,by rw [List.length_map];exact hl,hu,hid,hb,
    fun _ _ => accept_iff hid hu,fun _ => stream_iff hid hb⟩

end LangtonsAnt.Bilateral.Active.Lexicon
