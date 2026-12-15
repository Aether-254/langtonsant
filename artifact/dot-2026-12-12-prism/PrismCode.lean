import PrismSquare

/-!
# A complete prefix code for compatible read histories

Each code consists of the already-consumed discovery bits.
At a fixed observation length these strings are prefix-free,
and every infinite binary input belongs to exactly one cylinder.
-/
namespace LangtonsAnt.Pigment.Prism
open Chronicle Strata Ledger
set_option maxHeartbeats 0
variable {n : Nat} {xs ys : List Bool} {z : Stream}

def key (xs : List Bool) : List Bool :=
  word (fun i => (scan (trace (model xs)) i xs.length).getD false) (span xs)

theorem key_length (xs : List Bool) : (key xs).length=span xs := by
  simp [key,word]

theorem size_key (xs : List Bool) :
    size (trace (model xs)) xs.length=span xs :=
  size_actual _ _

theorem read_key (xs : List Bool) :
    key xs=word (unpack (trace (model xs))) (span xs) := by
  apply word_eq.mpr
  intro i l
  change (scan (trace (model xs)) i xs.length).getD false=_
  rw [scan_yes (x:=trace (model xs)) ⟨(model xs).toState,rfl⟩ (by rwa [size_key])]
  rfl

theorem key_cost (a : xs∈tree n) : (key xs).count true=dark xs := by
  have p := price_formula (x:=trace (model xs)) ⟨(model xs).toState,rfl⟩ xs.length
  have t : word (trace (model xs)) xs.length=xs := by
    rw [width a];exact (Gloss.sound a).1
  rw [size_key] at p
  unfold price board at p
  rw [t] at p
  rw [read_key]
  exact p.symm

theorem accepts (a : xs∈tree n) :
    key xs=word z (span xs) ↔ xs=word (expand z) n := by
  have t : word (trace (model xs)) n=xs := (Gloss.sound a).1
  have p : Physical (trace (model xs)) := ⟨(model xs).toState,rfl⟩
  have b := sync (n:=n) p (physical z)
  rw [Chronicle.split,←show xs.length=n from width a,size_key] at b
  rw [width a] at b
  rw [read_key,word_eq,←b,←word_eq,t]

theorem partition (z : Stream) (n : Nat) :
    ∃ xs∈tree n, key xs=word z (span xs) ∧
      ∀ ys∈tree n, key ys=word z (span ys) → ys=xs := by
  have h := listed (physical z) n
  exact ⟨_,h,(accepts h).mpr rfl,fun _ g => (accepts g).mp⟩

theorem prefix_free (a : xs∈tree n) (b : ys∈tree n)
    (e : (key xs).IsPrefix (key ys)) : xs=ys := by
  have l : span xs≤span ys := by simpa only [key_length] using e.length_le
  obtain ⟨r,t⟩ := e
  let z := unpack (trace (model ys))
  have h : key ys=word z (span ys) := read_key _
  have g : key xs=word z (span xs) := by
    have u := congrArg (List.take (span xs)) (t.trans h)
    rw [List.take_left' (key_length xs)] at u
    simpa only [word,←List.map_take,List.take_range,Nat.min_eq_left l] using u
  exact ((accepts a).mp g).trans ((accepts b).mp h).symm

#print axioms key_length
#print axioms key_cost
#print axioms accepts
#print axioms partition
#print axioms prefix_free
end LangtonsAnt.Pigment.Prism
