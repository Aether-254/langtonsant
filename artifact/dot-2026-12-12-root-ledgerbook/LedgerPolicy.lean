import BookWitness

/-!
# A pre-query ledger for moving site lists

A i is the list *before* querying time i. The initial list is
free. A query charges a miss iff the position is absent from
this pre-query list. After that, keeping the queried position,
retaining old entries and evicting entries are free. Each other
distinct site brought into the next list costs one prefetch.
Only transitions within the half-open window are charged.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Ledger
open Mouth.Pocket.Ten (trace rangeSize)
open Picket.Time (Covers)
noncomputable section

abbrev Plan := Nat → List Point

def Fits (A : Plan) (m n : Nat) := ∀ i<n, (A i).length≤m

def Demand (s : State) (A : Plan) (n : Nat) :=
  ∀ i, i+1<n → A (i+1) ⊆ trace s i :: A i

def bill (s : State) (A : Plan) (i : Nat) :=
  if trace s i ∈ A i then [] else [trace s i]

def extra (s : State) (A : Plan) : Nat → List Point
  | 0 => []
  | i+1 => ((A (i+1)).filter (fun p => decide (p∉trace s i :: A i))).eraseDups

def collect (B : Plan) (n : Nat) := ((List.range n).map B).flatten

def failures (s : State) (A : Plan) (n : Nat) := (collect (bill s A) n).length
def importsPaid (s : State) (A : Plan) (n : Nat) := (collect (extra s A) n).length
def charge (s : State) (A : Plan) (n : Nat) :=
  failures s A n + importsPaid s A n

variable {s : State} {A B : Plan} {i j n m : Nat} {p : Point}

theorem collect_zero (B : Plan) : collect B 0=[] := rfl

theorem collect_step (B : Plan) (n : Nat) :
    collect B (n+1)=collect B n ++ B n := by
  simp only [collect,List.range_succ,List.map_append,List.map_singleton,
    List.flatten_append,List.flatten_singleton]

theorem collect_mem : p∈collect B n ↔ ∃ i<n, p∈B i := by
  simp only [collect,List.mem_flatten,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨L,⟨i,hi,rfl⟩,hp⟩
    exact ⟨i,hi,hp⟩
  · rintro ⟨i,hi,hp⟩
    exact ⟨_,⟨i,hi,rfl⟩,hp⟩

theorem extra_mem : p∈extra s A (i+1) ↔ p∈A (i+1) ∧ p∉trace s i :: A i := by
  simp only [extra,List.mem_eraseDups,List.mem_filter,decide_eq_true_eq]

theorem included (hp : p∈trace s i :: A i) (hi : i<n) :
    p∈A 0 ++ collect (bill s A) n ++ collect (extra s A) n := by
  induction i generalizing p with
  | zero =>
    by_cases ha : p∈A 0
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ha)))
    have he := (List.mem_cons.mp hp).resolve_right ha
    subst p
    exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (collect_mem.mpr ⟨0,hi,by simp [bill,ha]⟩))))
  | succ i ih =>
    by_cases ha : p∈A (i+1)
    · by_cases he : p∈trace s i :: A i
      · exact ih he (by omega)
      exact List.mem_append.mpr (.inr (collect_mem.mpr ⟨_,hi,extra_mem.mpr ⟨ha,he⟩⟩))
    have he := (List.mem_cons.mp hp).resolve_right ha
    subst p
    exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (collect_mem.mpr ⟨_,hi,by simp [bill,ha]⟩))))

theorem cover (s : State) (A : Plan) (n : Nat) :
    Covers s n (A 0 ++ collect (bill s A) n ++ collect (extra s A) n) :=
  fun _ hi => included List.mem_cons_self hi

theorem span (s : State) (A : Plan) (n : Nat) :
    rangeSize s n ≤ (A 0).length + charge s A n := by
  have ht := RangePower.cover (s:=s) (t:=0) (n:=n)
    (A:=A 0 ++ collect (bill s A) n ++ collect (extra s A) n)
    (by intro i hi; rw [Nat.zero_add]; exact cover s A n i hi)
  simpa only [run_zero,charge,failures,importsPaid,List.length_append,Nat.add_assoc] using ht

theorem no_fee (h : Demand s A n) : importsPaid s A n=0 := by
  have he : collect (extra s A) n=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨i,hi,hh⟩ := collect_mem.mp hp
    cases i with
    | zero => simp [extra] at hh
    | succ i =>
      obtain ⟨hu,hn⟩ := extra_mem.mp hh
      exact hn (h i hi hu)
  rw [importsPaid,he,List.length_nil]

theorem free_iff : importsPaid s A n = 0 ↔ Demand s A n := by
  refine ⟨?_,no_fee⟩
  intro h i hi p hp
  have he := List.length_eq_zero_iff.mp h
  by_cases ht : p∈trace s i :: A i
  · exact ht
  have hx := (collect_mem (B:=extra s A)).mpr ⟨_,hi,extra_mem.mpr ⟨hp,ht⟩⟩
  rw [he] at hx
  contradiction

end
end LangtonsAnt.RangePower.Root.TraceBook.Ledger
