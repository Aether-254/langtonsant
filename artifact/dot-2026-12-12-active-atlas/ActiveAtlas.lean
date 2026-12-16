import ActiveTotal
import CoverPreflight

/-!
# Reusing only the checked blank-position cover

The coordinate list is independent of any per-cell recovery proof.
Counting list entries is enough; no proof of disjointness or
of first-visit exactness is used.
-/
namespace LangtonsAnt.Bilateral.Active.Atlas
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Total SingleSandbox

variable {s r : State} {p : Point} {es : List Nat} {xs ys : List Point} {i j m : Nat}

theorem size : earlyCells.length=2215 := by
  simp only [earlyCells,List.length_append]
  rfl

theorem short (j : Nat) (hj : j<13952) : (run blank j).pos ∈ earlyCells :=
  earlyCells_cover j hj

theorem subset : Labels.book 13952 ⊆ (blank::earlyCells.map singleBlack) := by
  intro r hr
  obtain he|he := List.mem_cons.mp hr
  · exact List.mem_cons.mpr (Or.inl he)
  obtain ⟨j,hj,ha⟩ := List.mem_map.mp he
  exact List.mem_cons.mpr (Or.inr
    (List.mem_map.mpr ⟨_,short j (List.mem_range.mp hj),ha⟩))

theorem total (hd : es.Nodup) (hh : ∀ i ∈ es, Early (run s i)) :
    es.length≤2223 := by
  have he := total_of subset hd hh
  rw [List.length_cons,List.length_map,size] at he
  exact he

theorem finite (h : ¬Moves s ∨ EventuallyStandard s) (hd : es.Nodup)
    (hh : ∀ i ∈ es, Total.Low (run s i)) : es.length≤2223 := by
  apply total hd (s:=s)
  intro i hi
  refine ⟨hh i hi,?_⟩
  intro he
  rcases h with hn|hs
  · exact hn ⟨i,Total.lift he⟩
  · have := Singleton.standard_floor he (hs.run i) (hh i hi)
    omega

end LangtonsAnt.Bilateral.Active.Atlas

/-!
# Threshold for an already translating low phase

Finding more low timestamps than the uniform pre-onset allowance
forces a low translating phase, hence cofinally many such times.
-/
namespace LangtonsAnt.Bilateral.Active.Atlas
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Total SingleSandbox

variable {s r : State} {p : Point} {es : List Nat} {xs ys : List Point} {i j m : Nat}

theorem detected (hd : es.Nodup) (hh : ∀ i ∈ es, Total.Low (run s i))
    (hl : 2223<es.length) : ∃ i ∈ es, Translates s i := by
  apply Classical.byContradiction
  intro hn
  apply Nat.not_le_of_lt hl
  exact total hd (s:=s) (fun i hi => ⟨hh i hi,fun he => hn ⟨i,hi,Total.lift he⟩⟩)

theorem reduction (s : State) : Many Total.Low s 2223 ↔ Many Total.Low s 13960 := by
  constructor
  · rintro ⟨es,hd,hh,hl⟩
    obtain ⟨i,hi,hg⟩ := detected hd hh hl
    exact (Total.criterion s).mpr ⟨i,hh i hi,hg⟩
  · rintro ⟨es,hd,hh,hl⟩
    exact ⟨es,hd,hh,by omega⟩

theorem criterion (s : State) :
    Many Total.Low s 2223 ↔ ∃ i, Total.Low (run s i) ∧ Translates s i :=
  (reduction s).trans (Total.criterion s)

theorem recurs (s : State) : Many Total.Low s 2223 ↔ Often Total.Low s :=
  (reduction s).trans (Total.recurs s)

theorem obstruction (h : Many Total.Low s 2223) :
    ¬EventuallyStandard s ∧
    ∃ p t P v, Singleton.Screen p P v t ∧ HighwayFrom (singleBlack p) 0 P v :=
  Total.obstruction ((reduction s).mp h)

end LangtonsAnt.Bilateral.Active.Atlas

/-!
# Removing ruled-out coordinates on nonstandard paths

On a nonstandard source there is no empty label and no late
contact. Discarding a certified prefix costs precisely that
many list entries, not that many units of wall-clock time.
-/
namespace LangtonsAnt.Bilateral.Active.Atlas
open Trim Debit Focus Compact Onset Onset.Cost
open Labels Total SingleSandbox

variable {s r : State} {p : Point} {es : List Nat} {xs ys : List Point} {i j m : Nat}

theorem origin : EventuallyStandard (singleBlack (0,0)) := by
  apply Classical.byContradiction
  intro hn
  have hf := Singleton.literal_cap (0,0)
  obtain ⟨zs,hz⟩ := hf.supply
  have hl := extent hf hz.clean (fun p => (hz.mem p).mp)
  have hb : (singleBlack (0,0)).board (singleBlack (0,0)).pos=true := rfl
  have hm := hz.head.mpr hb
  have hc : Cap (run (singleBlack (0,0)) 1) 0 := by
    apply capped
    refine ⟨_,hz.outflow hb,?_⟩
    rw [List.length_erase_of_mem hm]
    omega
  have hg : Cap (run (singleBlack (0,0)) 1) 1 := by
    obtain ⟨l,hh,ha⟩ := hc
    exact ⟨l,by omega,ha⟩
  obtain ⟨p,hp,_⟩ := Sparse.model (fun he => hn he.of_run) hg
  have he := extent hc.rotate hp.clean (fun p => (hp.mem p).mp)
  simp at he

theorem discard (hc : ∀ p ∈ earlyCells.take m, EventuallyStandard (singleBlack p))
    (hn : ¬EventuallyStandard s) (hd : es.Nodup)
    (hh : ∀ i ∈ es, Early (run s i)) : es.length≤2215-m := by
  have hm : es.length≤((earlyCells.drop m).map singleBlack).length := by
    apply named (s:=s) hd
    intro i hi
    have he : ¬EventuallyStandard (run s i) := fun h => hn h.of_run
    obtain ⟨p,_,hy,t,ht,hf⟩ := Sparse.early he (hh i hi).1
    have hb : p ∈ earlyCells := by
      have ha : (run blank t).pos=p := of_decide_eq_true hf.1
      exact ha ▸ short t ht
    have hp : p ∈ earlyCells.drop m := by
      rw [← List.take_append_drop m earlyCells] at hb
      exact (List.mem_append.mp hb).resolve_left (fun h => he (Sparse.pull hy (hc p h)))
    exact ⟨(hh i hi).2,List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,(Labels.tape hy).symm⟩⟩
  rwa [List.length_map,List.length_drop,size] at hm

theorem nonstandard (hn : ¬EventuallyStandard s) (hd : es.Nodup)
    (hh : ∀ i ∈ es, Early (run s i)) : es.length≤2214 := by
  apply discard (m:=1) _ hn hd hh
  intro p hp
  change p ∈ [(0,0)] at hp
  rw [List.mem_singleton.mp hp]
  exact origin

theorem absent (hn : ¬Moves s) (hd : es.Nodup)
    (hh : ∀ i ∈ es, Total.Low (run s i)) : es.length≤2214 := by
  apply nonstandard (s:=s) (fun hs => hn (Sparse.moves_of_standard hs)) hd
  exact fun i hi => ⟨hh i hi,fun he => hn ⟨i,Total.lift he⟩⟩

theorem trigger (h : Many Total.Low s 2214) : Moves s := by
  obtain ⟨es,hd,hh,hl⟩ := h
  exact Classical.byContradiction (fun hn => Nat.not_le_of_lt hl (absent hn hd hh))

end LangtonsAnt.Bilateral.Active.Atlas
