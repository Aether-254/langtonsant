import ActiveLabels
import ActiveRescue

/-!
# A long blank prefix cannot occur twice before pending contact

A read comparison of 12,184 symbols tests through 12,183 inclusive.
The known blank 104-periodicity from 12,080 then rules out equality
with any strict forward shift. This uses no fresh prefix computation.
-/
namespace LangtonsAnt.Bilateral.Active.Total
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Cadence Labels Rescue

variable {s r : State} {p q v : Point}
  {a b i j d k n t u l M R T : Nat} {es : List Nat}

theorem shift (hd : 0<d) (h : ∀ i, i<12184 → readColor blank i=readColor blank (d+i)) :
    False := by
  have ha : ∀ i, readColor blank (d+i)=readColor blank i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i<12184
      · exact (h i hi).symm
      have ha := blank_highway.reads_periodic (by omega : 12080≤i-104)
      have hb := blank_highway.reads_periodic (by omega : 12080≤d+(i-104))
      rw [show i-104+104=i by omega] at ha
      rw [show d+(i-104)+104=d+i by omega] at hb
      exact hb.trans ((ih (i-104) (by omega)).trans ha.symm)
  have hr : Reads blank 0 d := fun i _ => by rw [Nat.add_comm i d];exact ha i
  obtain ⟨v,hv⟩ := hr.highway
  have hc : Cap blank 0 :=
    ⟨[],Nat.le_refl _,fun _ hp => False.elim (Bool.noConfusion hp.2)⟩
  exact Singleton.needed ⟨d,v,hd,hv.drift_ne_zero hd,hv⟩ hc

theorem apart (h : Countdown s p t) (hd : 0<d) (hh : Long 13952 (run s d)) :
    t<d := by
  apply Nat.lt_of_not_ge
  intro hn
  have hw := hh.white (by omega)
  obtain ⟨q,j,hj,hq⟩ := hh
  have hx : d<t := by
    apply Nat.lt_of_le_of_ne hn
    intro he
    subst d
    have hb := (h.one.mem p).mp (List.mem_singleton.mpr rfl)
    rw [h.touch.1,board_unchanged_of_avoids s p t h.touch.2,hb.2] at hw
    contradiction
  obtain ⟨_,he⟩ := same_site h hx hq
  apply shift hd
  intro i hi
  exact (hq.blank i (by omega)).symm.trans
    ((read_after s d i).trans (h.blank _ (by omega)))

theorem distance (hi : Pending 13952 (run s i)) (hj : Pending 13952 (run s j))
    (he : i<j) : i+13953≤j := by
  obtain ⟨p,t,ht,hp⟩ := hi.long
  have hh : Long 13952 (run (run s i) (j-i)) := by
    rw [← run_add,Nat.add_sub_of_le (Nat.le_of_lt he)]
    exact hj.long
  have := apart hp (by omega : 0<j-i) hh
  omega

theorem barrier (hh : Long 13952 s)
    (h : ∀ i, i<12080 → readColor s (i+104)=readColor s i) : False := by
  obtain ⟨_,t,ht,hp⟩ := hh
  apply shift (d:=104) (by omega)
  intro i _
  rw [Nat.add_comm 104 i]
  by_cases he : i<12080
  · rw [← hp.blank i (by omega),← hp.blank (i+104) (by omega),h i he]
  · exact (blank_highway.reads_periodic (by omega : 12080≤i)).symm

end LangtonsAnt.Bilateral.Active.Total

/-!
# Every later long start lies in two fixed-length windows

The windows are relative to the first pending contact and the
actual archival alignment. No claim is made that there are no
low times in the last 12,183 steps before alignment.
-/
namespace LangtonsAnt.Bilateral.Active.Total
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Cadence Labels Rescue

variable {s r : State} {p q v : Point}
  {a b i j d k n t u l M R T : Nat} {es : List Nat}

theorem after_tail (hg : Reads s M 104) (hh : Long 13952 (run s d)) : d<M := by
  apply Nat.lt_of_not_ge
  intro hd
  apply barrier hh
  intro i _
  rw [read_after,read_after,← Nat.add_assoc]
  exact hg (d+i) (by omega)

theorem after_fragment (hg : Segment s 52421 R) (hh : Long 13952 (run s d))
    (hd : 52421≤d) : R<d+12184 := by
  apply Nat.lt_of_not_ge
  intro he
  apply barrier hh
  intro i hi
  rw [read_after,read_after,← Nat.add_assoc]
  exact hg (d+i) (by omega) (by omega)

def Interval (R d : Nat) :=
  d<52421 ∨ (R<d+12184 ∧ d<R+8603)

theorem recover (h : Pattern s) :
    ∃ R, 52421≤R ∧ ∀ d, Long 13952 (run s d) → Interval R d := by
  rcases h with hh|⟨R,hR,he,hg⟩
  · refine ⟨52421,by omega,?_⟩
    intro d hd
    have := after_tail hh hd
    exact Or.inl (by omega)
  · refine ⟨R,hR,?_⟩
    intro d hd
    by_cases hl : d<52421
    · exact Or.inl hl
    · exact Or.inr ⟨after_fragment he hd (by omega),after_tail hg hd⟩

theorem route (h : Pending 13952 s) :
    ∃ t R, 13952≤t ∧ 52421≤R ∧
      ∀ d, 0<d → Pending 13952 (run s d) → t<d ∧ Interval R (d-t) := by
  obtain ⟨p,t,ht,hc,hy,hp⟩ := h
  have hh : Pattern (run s t) := by
    apply (Rescue.pattern hc ht).copy
    funext j
    rw [read_after,read_after,Labels.tape hy]
  obtain ⟨R,hR,hr⟩ := recover hh
  refine ⟨t,R,ht,hR,?_⟩
  intro d hd hg
  have hl := apart hp hd hg.long
  refine ⟨hl,hr _ ?_⟩
  rw [← run_add,Nat.add_sub_of_le (Nat.le_of_lt hl)]
  exact hg.long

end LangtonsAnt.Bilateral.Active.Total

/-!
# At most seven large contacts on the entire tape

The first selected sample gets label 0. Later samples in the long
transient get labels 1..4. Those at the alignment end get labels
5..6. The arithmetic uses the exact strict endpoints.
-/
namespace LangtonsAnt.Bilateral.Active.Total
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Cadence Labels Rescue

variable {s r : State} {p q v : Point}
  {a b i j d k n t u l M R T : Nat} {es : List Nat}

def Window (a t R i : Nat) :=
  i=a ∨ (a+t<i ∧ Interval R (i-a-t))

def tag (a t R i : Nat) :=
  if i=a then 0 else if i-a-t<52421 then 1+(i-a-t)/13953
  else 5+(i-a-t+12184-R)/13953

theorem bound (hi : Window a t R i) : tag a t R i<7 := by
  unfold tag
  unfold Window Interval at hi
  split
  · omega
  · split <;> omega

theorem ordered (hi : Window a t R i) (hj : Window a t R j)
    (hl : i+13953≤j) : tag a t R i<tag a t R j := by
  have hn : j≠a := by unfold Window at hi;omega
  unfold tag
  rw [ite_eq_right hn]
  by_cases hp : i=a
  · rw [ite_eq_left hp]
    split <;> omega
  rw [ite_eq_right hp]
  unfold Window Interval at hi hj
  split <;> split <;> omega

theorem range (h : ∀ i ∈ es, Pending 13952 (run s i)) (he : ∃ i, i ∈ es) :
    ∃ a t R, 13952≤t ∧ 52421≤R ∧ ∀ i ∈ es, Window a t R i := by
  obtain ⟨a,ha,hm⟩ := exists_first_nat (fun i => i ∈ es) he
  obtain ⟨t,R,ht,hR,hg⟩ := route (h a ha)
  refine ⟨a,t,R,ht,hR,?_⟩
  intro i hi
  by_cases hl : i=a
  · exact Or.inl hl
  have hx : a≤i := Nat.le_of_not_gt (fun he => hm _ he hi)
  have hh : Pending 13952 (run (run s a) (i-a)) := by
    rw [← run_add,Nat.add_sub_of_le hx]
    exact h i hi
  obtain ⟨hy,hz⟩ := hg (i-a) (by omega) hh
  exact Or.inr ⟨by omega,hz⟩

theorem seven (hd : es.Nodup) (h : ∀ i ∈ es, Pending 13952 (run s i)) :
    es.length≤7 := by
  by_cases he : ∃ i, i ∈ es
  · obtain ⟨a,t,R,_,_,hr⟩ := range h he
    have hx : (es.map (tag a t R)).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ hd
      intro i j hi hj hne heq
      by_cases hl : i<j
      · exact Nat.ne_of_lt
          (ordered (hr i hi) (hr j hj) (distance (h i hi) (h j hj) hl)) heq
      · exact Nat.ne_of_lt
          (ordered (hr j hj) (hr i hi) (distance (h j hj) (h i hi) (by omega))) heq.symm
    have hy : es.map (tag a t R) ⊆ List.range 7 := by
      intro y hm
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      exact List.mem_range.mpr (bound (hr i hi))
    simpa only [List.length_map,List.length_range] using hx.length_le_of_subset hy
  · cases es with
    | nil => exact Nat.zero_le _
    | cons i l => exact False.elim (he ⟨i,List.mem_cons_self⟩)

end LangtonsAnt.Bilateral.Active.Total

/-!
# A single cardinal bound over the entire pre-onset orbit

The initial board can have infinite support. Time-zero contacts
and the empty-active case both belong to the finite tape roster.
-/
namespace LangtonsAnt.Bilateral.Active.Total
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Cadence Labels Rescue

variable {s r : State} {p q v : Point}
  {a b i j d k n t u l M R T : Nat} {es : List Nat}

def Low (s : State) := Cap s 1
def Early (s : State) := Low s ∧ ¬Translates s 0

theorem total_of {rs : List State} (hbook : Labels.book 13952 ⊆ rs)
    (hd : es.Nodup) (hh : ∀ i ∈ es, Early (run s i)) :
    es.length≤rs.length+7 := by
  classical
  let f := fun i => decide (Named s (Labels.book 13952) i)
  have hn : (es.filter f).length≤rs.length := by
    apply named (s:=s) (hd.filter _)
    intro i hi
    have hx : Named s (Labels.book 13952) i := of_decide_eq_true (List.mem_filter.mp hi).2
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hx.2
    exact ⟨hx.1,List.mem_map.mpr ⟨r,hbook hr,he⟩⟩
  have hl : (es.filter (fun i => ¬f i)).length≤7 := by
    apply seven (s:=s) (hd.filter _)
    intro i hi
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hi
    have he : ¬Named s (Labels.book 13952) i := by simpa [f] using hf
    exact (timed 13952 (s:=s) (i:=i) (hh i hm).2 (hh i hm).1).resolve_left he
  have hg := List.length_eq_countP_add_countP f (l:=es)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter] at hg
  omega

theorem total (hd : es.Nodup) (hh : ∀ i ∈ es, Early (run s i)) :
    es.length≤13960 := by
  have he := total_of (rs:=Labels.book 13952) (by intro r hr;exact hr) hd hh
  rw [Labels.length] at he
  exact he

theorem lift (h : Translates (run s i) 0) : Translates s i := by
  obtain ⟨P,w,hP,hw,hg⟩ := h
  refine ⟨P,w,hP,hw,?_⟩
  intro n hn
  have hx := hg (n-i) (Nat.zero_le _)
  rw [← run_add,← run_add,← Nat.add_assoc,Nat.add_sub_of_le hn] at hx
  exact hx

theorem finite (h : ¬Moves s ∨ EventuallyStandard s) (hd : es.Nodup)
    (hh : ∀ i ∈ es, Low (run s i)) : es.length≤13960 := by
  apply total hd (s:=s)
  intro i hi
  refine ⟨hh i hi,?_⟩
  intro he
  rcases h with hn|hs
  · exact hn ⟨i,lift he⟩
  · have := Singleton.standard_floor he (hs.run i) (hh i hi)
    omega

theorem settles (s : State) : ∃ N, ∀ n, N≤n → Low (run s n) → Translates s n := by
  apply Classical.byContradiction
  intro hn
  have hf : Often Early s := by
    intro N
    apply Classical.byContradiction
    intro he
    apply hn
    refine ⟨N,?_⟩
    intro n hg hh
    exact lift (Classical.byContradiction (fun hx => he ⟨n,hg,hh,hx⟩))
  obtain ⟨xs,hx,hh,hl⟩ := hf.list 13961
  have := total hx hh
  omega

end LangtonsAnt.Bilateral.Active.Total

/-!
# A finite-count criterion for recurrent low phases

This is about future-active sites; observing a bare black bitmap
does not in general certify that all its unused sites are inactive.
-/
namespace LangtonsAnt.Bilateral.Active.Total
open Trim Debit Focus Compact Onset Onset.Cost Oblique.Clock
open Roster Surplus Cadence Labels Rescue

variable {s r : State} {p q v : Point}
  {a b i j d k n t u l M R T : Nat} {es : List Nat}

theorem detected (hd : es.Nodup) (hh : ∀ i ∈ es, Low (run s i))
    (hl : 13960<es.length) : ∃ i ∈ es, Translates s i := by
  apply Classical.byContradiction
  intro hn
  apply Nat.not_le_of_lt hl
  exact total hd (s:=s) (fun i hi => ⟨hh i hi,fun he => hn ⟨i,hi,lift he⟩⟩)

theorem criterion (s : State) : Many Low s 13960 ↔ ∃ i, Low (run s i) ∧ Translates s i := by
  constructor
  · rintro ⟨es,hd,hh,hl⟩
    obtain ⟨i,hi,hg⟩ := detected hd hh hl
    exact ⟨i,hh i hi,hg⟩
  · rintro ⟨i,hc,P,v,hp,_,he⟩
    have ho : Often Low s := by
      intro N
      have hn : N≤N*P := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N hp
      exact ⟨i+N*P,by omega,Density.repeats he (k:=1) hc N⟩
    obtain ⟨es,hd,hh,hl⟩ := ho.list 13961
    exact ⟨es,hd,hh,by omega⟩

theorem recurs (s : State) : Many Low s 13960 ↔ Often Low s := by
  constructor
  · intro h
    obtain ⟨i,hc,P,v,hp,_,he⟩ := (criterion s).mp h
    intro N
    have hn : N≤N*P := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N hp
    exact ⟨i+N*P,by omega,Density.repeats he (k:=1) hc N⟩
  · intro h
    obtain ⟨es,hd,hh,hl⟩ := h.list 13961
    exact ⟨es,hd,hh,by omega⟩

theorem obstruction (h : Many Low s 13960) :
    ¬EventuallyStandard s ∧
    ∃ p t P v, Singleton.Screen p P v t ∧ HighwayFrom (singleBlack p) 0 P v := by
  obtain ⟨i,hc,P,v,hp,_,he⟩ := (criterion s).mp h
  have hy := suffix he (Nat.le_refl _)
  obtain ⟨hn,_,q,t,_,_,hg,hf⟩ := Singleton.required hp hy hc
  exact ⟨fun hs => hn (hs.run i),q,t,P,_,hf,hg⟩

end LangtonsAnt.Bilateral.Active.Total
