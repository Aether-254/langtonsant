import QuietStop

/-!
# Exact optimization over any nonempty legal dictionary

Q(W) maximizes over all legal W-keys. For a restricted dictionary
only the first W-key of the quiet interval must belong to it.
The maximizing canonical realization has at most W initial black
sites and is covered by its W-query prefix.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Exact
open Pigment.Ledger (Covered model)
open Pigment.Prism (tree)
open Lexicon (mark)

def score (W : Nat) (D : List (List Bool)) :=
  ((D.map (reach W)).max?).getD 0

def Q (W : Nat) := score W (tree W)

variable {s : State} {W a n : Nat} {x : List Bool} {D E : List (List Bool)}

theorem lower (W : Nat) (hx : x∈D) : reach W x≤score W D := by
  have hi : reach W x∈D.map (reach W) := List.mem_map_of_mem hx
  rw [score,List.max?_eq_some_max (List.ne_nil_of_mem hi)]
  exact List.le_max_of_mem hi

theorem attained (W : Nat) (hd : D≠[]) : ∃ x∈D, reach W x=score W D := by
  have hu : D.map (reach W)≠[] := by simpa using hd
  have hx := List.max_mem hu
  rw [score,List.max?_eq_some_max hu]
  exact List.mem_map.mp hx

theorem mono (W : Nat) (h : D⊆E) : score W D≤score W E := by
  by_cases hd : D=[]
  · rw [hd];exact Nat.zero_le _
  obtain ⟨x,hx,he⟩ := attained W hd
  rw [←he]
  exact lower W (h hx)

theorem subset (hW : 0<W) (hd : D≠[]) (hs : D⊆tree W) :
    (∃ s a, W≤a ∧ readSuffix s W a∈D ∧ mark s W a n=0) ↔ n≤score W D := by
  constructor
  · rintro ⟨s,a,ha,hx,hz⟩
    exact Nat.le_trans (upper hW ha hz) (lower W hx)
  · intro hn
    obtain ⟨x,hx,he⟩ := attained W hd
    exact ⟨_,W,Nat.le_refl _,(model_key (hs hx)).symm ▸ hx,
      (reachable hW (hs hx)).mpr (by rwa [he])⟩

theorem nonempty (W : Nat) : tree W≠[] :=
  List.ne_nil_of_mem (Lexicon.physical blank W W)

theorem maximum (W : Nat) : ∃ x∈tree W, reach W x=Q W :=
  attained W (nonempty W)

theorem limit (hW : 0<W) : Q W<TwoWay.cost W := by
  obtain ⟨x,hx,he⟩ := maximum W
  rw [←he]
  exact paid hW hx _

theorem bounded (hW : 0<W) (ha : W≤a) (hz : mark s W a n=0) : n≤Q W :=
  Nat.le_trans (upper hW ha hz) (lower W (Lexicon.physical _ _ _))

theorem complete (hW : 0<W) :
    (∃ s a, W≤a ∧ mark s W a n=0) ↔ n≤Q W := by
  constructor
  · rintro ⟨s,a,ha,hz⟩
    exact bounded hW ha hz
  · intro hn
    obtain ⟨x,hx,he⟩ := maximum W
    rw [←he] at hn
    exact ⟨_,W,Nat.le_refl _,(reachable hW hx).mpr hn⟩

theorem witness (hW : 0<W) :
    ∃ f : FiniteState, f.pos=(0,0) ∧ f.dir=.north ∧ f.black.Nodup ∧
      f.black.length≤W ∧ Covered f W ∧ Stored f.toState W W ∧
      mark f.toState W W (Q W)=0 ∧
      cacheMissBit f.toState W (W+Q W)=false ∧
      (cacheEviction f.toState W (W+Q W)).length=1 ∧
      mark f.toState W W (Q W+1)=1 := by
  obtain ⟨x,hx,he⟩ := maximum W
  obtain ⟨hd,hl,hc,hs⟩ := model_initial hx
  rw [←he]
  exact ⟨model x,rfl,rfl,hd,hl,hc,hs,(reachable hW hx).mpr (Nat.le_refl _),ends hW hx⟩

end LangtonsAnt.BlackCountBound.Sluice.Exact
