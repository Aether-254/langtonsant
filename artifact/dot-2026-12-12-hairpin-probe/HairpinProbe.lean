import HairpinVista

/-!
# Two-display adaptive query model

A deterministic tree has at most b bit probes on a path. Every
internal node independently selects one visible point on either
ordinary board (true means terminal, false means initial). The
subtrees may be unrelated. A leaf supplies an arbitrary natural
estimate of the common physical onset. M and the two poses, boxes
and black counts of this family are fixed before selecting a tree.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Probe
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k M E : Nat}

inductive Tree (V : Point → Prop) : Nat → Type where
  | done {b : Nat} (t : Nat) : Tree V b
  | ask {b : Nat} (out : Bool) (p : Point) (ok : V p)
      (yes no : Tree V b) : Tree V (b+1)

def runTree (s r : State) : {b : Nat} → Tree V b → Nat
  | _, .done t => t
  | _, .ask out p _ yes no =>
      if (if out then r else s).board p then runTree s r yes else runTree s r no

/-- The sharp construction needs only terminal observations, all
on the diagnostic ray. No such restriction is imposed in the lower
bound. -/
def RayOnly : {b : Nat} → Tree V b → Prop
  | _, .done _ => True
  | _, .ask out p _ yes no =>
      out=true ∧ (∃ i, p=lamp i) ∧ RayOnly yes ∧ RayOnly no

def Near (E k t : Nat) : Prop := t ≤ 21+4*k+E ∧ 21+4*k ≤ t+E

def Correct (M E : Nat) (x : Tree V b) :=
  ∀ k : Nat, 33+2*k≤M → Near E k (runTree (startAt k M) (endAt k M) x)

def Feasible (V : Point → Prop) (M b E : Nat) :=
  ∃ x : Tree V b, Correct M E x

def ByRay (V : Point → Prop) (M b E : Nat) :=
  ∃ x : Tree V b, RayOnly x ∧ Correct M E x

theorem locality (x : Tree V b) {s r s' r' : State}
    (hs : Reads V s s') (hr : Reads V r r') :
    runTree s r x = runTree s' r' x := by
  induction x with
  | done => rfl
  | ask out p ok yes no hy hn =>
    have h : (if out then r else s).board p=(if out then r' else s').board p := by
      cases out
      · exact hs.cells p ok
      · exact hr.cells p ok
    rw [runTree,runTree,h,hy,hn]

theorem visible_bound (hv : Access V M H) (hf : Feasible V M b E) :
    2*((M-33)/2-(H-2).toNat)≤E := by
  obtain ⟨x,hx⟩ := hf
  apply lower hv
  refine ⟨fun s r => runTree s r x,?_,hx⟩
  intro _ _ _ _ hs hr _ _ _ _ _ _ _ _
  exact locality x hs hr

theorem byRay_feasible (h : ByRay V M b E) : Feasible V M b E := by
  obtain ⟨x,_,hx⟩ := h
  exact ⟨x,hx⟩

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Probe

/-!
# Decision-tree packing without interval hypotheses

Every leaf can be charged an interval of at most floor(E/2)+1
candidate indices, even when the actual transcript class is not
an interval. Concatenating the charges does not require disjointness.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Probe
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k M E : Nat}

def slots (b E : Nat) := 2^b*(E/2+1)

theorem slots_floor (b E : Nat) : E/2+1≤slots b E :=
  Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem slots_step (b E : Nat) : slots (b+1) E = slots b E + slots b E := by
  unfold slots
  rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul]

def charge (E : Nat) : {b : Nat} → Tree V b → List Nat
  | _, .done t => List.range' ((t+3-(E+21))/4) (E/2+1)
  | _, .ask _ _ _ yes no => charge E yes ++ charge E no

theorem charge_length (x : Tree V b) : (charge E x).length ≤ slots b E := by
  induction x with
  | done =>
    rw [charge,List.length_range']
    exact slots_floor _ _
  | ask out p ok yes no hy hn =>
    rw [charge,List.length_append,slots_step]
    exact Nat.add_le_add hy hn

theorem charge_mem (x : Tree V b) {s r : State}
    (h : Near E k (runTree s r x)) : k ∈ charge E x := by
  induction x with
  | done t =>
    rw [charge,List.mem_range'_1]
    rw [Near,runTree] at h
    omega
  | ask out p ok yes no hy hn =>
    rw [charge,List.mem_append]
    rw [runTree] at h
    by_cases hit : (if out then r else s).board p=true
    · rw [ite_eq_left hit] at h
      exact Or.inl (hy h)
    · rw [ite_eq_right hit] at h
      exact Or.inr (hn h)

theorem packing (x : Tree V b) {ks : List Nat} (hn : ks.Nodup)
    (h : ∀ k ∈ ks, ∃ s r, Near E k (runTree s r x)) :
    ks.length ≤ slots b E := by
  have hsub : ks ⊆ charge E x := by
    intro k hk
    obtain ⟨s,r,he⟩ := h k hk
    exact charge_mem x he
  exact Nat.le_trans (hn.length_le_of_subset hsub) (charge_length x)

theorem family_range (M k : Nat) : k ∈ List.range ((M-31)/2) ↔ 33+2*k≤M := by
  rw [List.mem_range]
  omega

theorem leaf_bound (hf : Feasible V M b E) : (M-31)/2 ≤ slots b E := by
  obtain ⟨x,hx⟩ := hf
  have h : ∀ k ∈ List.range ((M-31)/2), ∃ s r, Near E k (runTree s r x) := by
    intro k hk
    exact ⟨_,_,hx k ((family_range M k).mp hk)⟩
  have hp := packing x List.nodup_range h
  rwa [List.length_range] at hp

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Probe

/-!
# Search using only the terminal ray

Split the half-open block [a,c) at max(a+1,c−slots b E).
Both children fit the smaller capacity. Keeping all the
indistinguishable indices at the right of the ordered range
guarantees that every internal split can actually be read.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Probe
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k M E : Nat}

variable {d : Nat}

def Handles (M E a c : Nat) (x : Tree V b) :=
  ∀ k : Nat, 33+2*k≤M → a≤k → k<c →
    Near E k (runTree (startAt k M) (endAt k M) x)

theorem one_block (hw : c≤a+(E/2+1)) :
    ∃ x : Tree V b, RayOnly x ∧ Handles M E a c x := by
  refine ⟨.done (21+2*(a+c-1)),by simp [RayOnly],?_⟩
  intro k _ ha hc
  rw [Near,runTree]
  omega

theorem binary (hv : ∀ i : Nat, i<d → V (lamp i))
    (ha : a<c) (hp : c≤a+slots b E) (hd : c≤d+(E/2+1)) :
    ∃ x : Tree V b, RayOnly x ∧ Handles M E a c x := by
  induction b generalizing a c with
  | zero =>
    have h : slots 0 E = E/2+1 := by simp [slots]
    exact one_block (by omega)
  | succ b ih =>
    by_cases hw : c≤a+(E/2+1)
    · exact one_block hw
    rw [slots_step] at hp
    let m := max (a+1) (c-slots b E)
    have cap := slots_floor b E
    have hm : a<m ∧ m<c ∧ m≤d ∧ m≤a+slots b E ∧ c≤m+slots b E := by
      unfold m
      omega
    obtain ⟨y,ry,hy⟩ := ih (a:=m) (c:=c) (by omega) (by omega) hd
    obtain ⟨n,rn,hn⟩ := ih (a:=a) (c:=m) (by omega) (by omega) (by omega)
    refine ⟨.ask true (lamp (m-1)) (hv _ (by omega)) y n,?_,?_⟩
    · exact ⟨rfl,⟨m-1,rfl⟩,ry,rn⟩
    intro k hk hka hkc
    rw [runTree]
    change Near E k (if (endAt k M).board (lamp (m-1))=true then
      runTree (startAt k M) (endAt k M) y else runTree (startAt k M) (endAt k M) n)
    by_cases hit : m-1<k
    · rw [ite_eq_left ((readout hk (m-1)).2.mpr hit)]
      exact hy _ hk (by omega) hkc
    · rw [ite_eq_right (mt (readout hk (m-1)).2.mp hit)]
      exact hn _ hk hka (by omega)

theorem construct (hv : ∀ i : Nat, i<d → V (lamp i))
    (hd : 2*((M-33)/2-d)≤E) (hp : (M-31)/2 ≤ slots b E) :
    ByRay V M b E := by
  have h := slots_floor b E
  let c := (M-33)/2+1
  obtain ⟨x,r,hx⟩ := binary (M:=M) (b:=b) (E:=E) (a:=0) (c:=c) hv
    (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
  exact ⟨x,r,fun k hk => hx k hk (Nat.zero_le k) (by unfold c;omega)⟩

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Probe

/-!
# Exact tradeoff between visible region, probe budget and time error
-/
namespace LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Probe
open TimeReversal Onset Plane

variable {V : Point → Prop} {H : Int} {a b c k M E : Nat}

theorem feasible_iff (hv : Access V M H) :
    Feasible V M b E ↔
      2*((M-33)/2-(H-2).toNat)≤E ∧ (M-31)/2 ≤ 2^b*(E/2+1) := by
  constructor
  · intro h
    exact ⟨visible_bound hv h,leaf_bound h⟩
  · rintro ⟨hd,hp⟩
    exact byRay_feasible (construct (d:=(H-2).toNat) (fun i hi => hv.scan i (by omega)) hd hp)

theorem ray_optimal (hv : Access V M H) : ByRay V M b E ↔ Feasible V M b E := by
  refine ⟨byRay_feasible,?_⟩
  intro h
  obtain ⟨hd,hp⟩ := (feasible_iff hv).mp h
  exact construct (d:=(H-2).toNat) (fun i hi => hv.scan i (by omega)) hd hp

theorem visible_iff (H : Int) (M b E : Nat) :
    Feasible (Visible H) M b E ↔
      2*((M-33)/2-(H-2).toNat)≤E ∧ (M-31)/2 ≤ 2^b*(E/2+1) :=
  feasible_iff (low_access M H)

theorem shell_iff (M W b E : Nat) :
    Feasible (Shell M W) M b E ↔
      2*((M-33)/2-(W-5))≤E ∧ (M-31)/2 ≤ 2^b*(E/2+1) := by
  rw [feasible_iff (shell_access M W)]
  omega

theorem shell_exact (M W b : Nat) :
    Feasible (Shell M W) M b 0 ↔ (M-33)/2≤W-5 ∧ (M-31)/2≤2^b := by
  rw [shell_iff]
  omega

theorem full_ray (ha : ∀ i : Nat, i<(M-33)/2 → V (lamp i)) :
    Feasible V M b E ↔ (M-31)/2 ≤ 2^b*(E/2+1) := by
  refine ⟨leaf_bound,?_⟩
  intro h
  exact byRay_feasible (construct ha (by omega) h)

theorem unrestricted (M b E : Nat) :
    Feasible (fun _ => True) M b E ↔ (M-31)/2 ≤ 2^b*(E/2+1) :=
  full_ray (fun _ _ => trivial)

theorem report_minimum (M b E : Nat) :
    (M-31)/2 ≤ 2^b*(E/2+1) ↔ 2*((M-33)/2 / 2^b) ≤ E := by
  have eq : (M-31)/2 ≤ 2^b*(E/2+1) ↔ (M-33)/2 / 2^b < E/2+1 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b), Nat.mul_comm (E/2+1)]
    have h : 0 < 2^b*(E/2+1) := Nat.mul_pos (Nat.two_pow_pos b) (Nat.succ_pos (E/2))
    omega
  rw [eq]
  omega

theorem minimax (hv : Access V M H) :
    Feasible V M b E ↔
      2*max ((M-33)/2-(H-2).toNat) ((M-33)/2 / 2^b) ≤ E := by
  rw [feasible_iff hv,report_minimum]
  omega

theorem shell_minimax (M W b E : Nat) :
    Feasible (Shell M W) M b E ↔
      2*max ((M-33)/2-(W-5)) ((M-33)/2 / 2^b) ≤ E := by
  rw [shell_iff,report_minimum]
  omega

theorem unrestricted_exact (M b : Nat) :
    Feasible (fun _ => True) M b 0 ↔ (M-31)/2≤2^b := by
  rw [unrestricted]
  omega

end LangtonsAnt.Bilateral.Hairpin.Pump.Balance.Vista.Probe
