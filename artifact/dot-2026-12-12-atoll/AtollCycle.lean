import AtollWalk

/-! # Reading a finite cycle and counting its tokens -/
namespace LangtonsAnt.OddTransit.Atoll

theorem tour_list {m : Flags} (n : Nat) (F : Nat → Letter)
    (h : ∀ i, m.step (F i) (F (i+1))=true) :
    m.tour (F (n+1)) (F 0) ((List.range n).map fun i => F (i+1)) := by
  induction n generalizing F with
  | zero => exact Bool.or_eq_true_iff.mpr (.inl (h 0))
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    exact ⟨Bool.or_eq_true_iff.mpr (.inl (h 0)),ih (fun i => F (i+1)) (fun i => h (i+1))⟩

theorem closes {m : Flags} {n : Nat} {pool : Letter} (hn : 0<n)
    (F : Nat → Letter) (h : ∀ i, m.step (F i) (F (i+1))=true)
    (he : F n=F 0) (ha : (F 0).a=1)
    (hp : Letter.total ((List.range n).map F) = pool) : m.safe pool ≠ true := by
  cases n with
  | zero => contradiction
  | succ n =>
    have ht := tour_list n F h
    rw [he] at ht
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,Letter.total] at hp
    rw [←hp]
    exact Flags.impossible ht ha

theorem project (f : Letter → Nat) (h₀ : f .nil=0)
    (hf : ∀ x y, f (x.add y)=f x+f y) (ls : List Letter) :
    f (Letter.total ls) = (ls.map f).sum := by
  induction ls with
  | nil => exact h₀
  | cons l ls ih => simp [Letter.total,hf,ih]

def mark (x l : Int) : Nat := if x=l then 1 else 0

def index (k b : Int) (i : Nat) := (b+i)%k

theorem once {k b x : Int} (hk : 0<k) (hx : x%k=x) :
    ((List.range k.toNat).map fun i => mark x (index k b i)).sum=1 := by
  let j := ((x-b)%k).toNat
  have hr : 0 ≤ (x-b)%k := Int.emod_nonneg _ (by omega)
  have hu := Int.emod_lt_of_pos (x-b) hk
  have hiff (i : Nat) (hi : i<k.toNat) : x=index k b i ↔ i=j := by
    have hi' : (i:Int)%k=i := Int.emod_eq_of_lt (by omega) (by omega)
    unfold index
    rw [←hx,Int.emod_eq_emod_iff_emod_sub_eq_zero,←Int.sub_sub,
      ←Int.emod_eq_emod_iff_emod_sub_eq_zero,hi']
    unfold j
    omega
  have count (xs : List Nat) (h : xs ⊆ List.range k.toNat) :
      (xs.map fun i => mark x (index k b i)).sum = xs.countP (fun i => i==j) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have hl := hiff i (List.mem_range.mp (h List.mem_cons_self))
      have hr := ih (fun _ hi => h (List.mem_cons_of_mem _ hi))
      rw [List.map_cons,List.sum_cons,hr,List.countP_cons]
      simp [mark,hl]
      split <;> omega
  rw [count _ (fun _ hi => hi),List.countP_eq_length_filter]
  have hn := (List.nodup_range (n:=k.toNat)).filter (fun i => i==j)
  have hp := (List.perm_ext_iff_of_nodup hn (show [j].Nodup by simp)).mpr (by
    intro i
    have hj : j < k.toNat := by unfold j;omega
    simp only [List.mem_filter,List.mem_range,beq_iff_eq,List.mem_singleton]
    exact ⟨And.right,fun e => ⟨e.symm ▸ hj,e⟩⟩)
  exact hp.length_eq

def amount (xs : List Int) (l : Int) := xs.countP (fun x => x==l)

private theorem distribute (f g : Nat → Nat) (xs : List Nat) :
    (xs.map fun i => f i+g i).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,ih];omega

theorem tally {k b : Int} (hk : 0<k) (xs : List Int) (h : ∀ x∈xs, x%k=x) :
    ((List.range k.toNat).map fun i => amount xs (index k b i)).sum=xs.length := by
  induction xs with
  | nil =>
    have hc (ls : List Nat) : (ls.map fun i => amount [] (index k b i)).sum=0 := by
      induction ls with
      | nil => rfl
      | cons i ls ih => simp [ih,amount] at *
    exact hc _
  | cons x xs ih =>
    have he (l : Int) : amount (x::xs) l=mark x l + amount xs l := by
      simp [amount,List.countP_cons,mark]
      split <;> omega
    simp only [he,List.length_cons]
    rw [distribute (fun i => mark x (index k b i)) (fun i => amount xs (index k b i)),
      once hk (h x List.mem_cons_self),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    omega

end LangtonsAnt.OddTransit.Atoll
