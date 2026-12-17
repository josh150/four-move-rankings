module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
/-!
# Four moves and the price of separation

A step flips the addressed bit. A missing destination stops the machine.
Unit gain is required on every edge, and span covers every pair of states.
Run tracks memory. Path forgets memory between successive arcs.
-/
noncomputable section
namespace Gap
variable {k : ℕ}
inductive Q (k : ℕ)
| s
| a (i : Fin k)
| b (i : Fin k)
| c (i : Fin k)
| d (i : Fin k)
open Q
abbrev Bit (k : ℕ) := Fin (k+1)
abbrev Mem (k : ℕ) := Bit k → Bool
def addr : Q k → Bit k
| s => 0
| a i | b i | d i => i.castSucc
| c i => i.succ
def dest : Q k → Bool → Option (Q k)
| s, false => some s
| s, true => if h : 0 < k then some (a ⟨0,h⟩) else none
| a i, false => some (d i)
| a i, true => some (b i)
| b i, true => some (c i)
| c i, false => some (a i)
| d i, false => if h : i.val+1 < k then some (a ⟨_,h⟩) else some s
| _, _ => none
def flip (x : Mem k) (i : Bit k) : Mem k :=
  Function.update x i (!x i)
def UnitGain (R : Q k → Mem k → ℝ) :=
  ∀ q x r, dest q (x (addr q)) = some r → R q x + 1 ≤ R r (flip x (addr q))
def Span (R : Q k → Mem k → ℝ) (v : ℝ) :=
  ∀ q x r y, R q x - R r y ≤ v
def sep (J : Q k → ℝ) (F : Mem k → ℝ) := fun q x => J q + F x
def w (n : ℕ) : ℝ := 4*2^n-3
def price (n : ℕ) : ℝ := 12*2^n-3*(n:ℝ)-11
def field (x : Mem k) : ℝ := ∑ i, if x i then w i.val else 0
inductive Run : ℕ → Q k → Mem k → Prop
| nil (q x) : Run 0 q x
| step {q x r n} : dest q (x (addr q)) = some r →
    Run n r (flip x (addr q)) → Run (n+1) q x

inductive Path : Q k → Q k → Prop
| refl (q) : Path q q
| arc {q r} (t) : dest q t = some r → Path q r
| join {q r u} : Path q r → Path r u → Path q u

def pre (n : ℕ) : Mem k := fun j => decide (j.val < n)
theorem up (i : Bit k) : flip (pre i.val) i = pre (i.val+1) := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip,pre]
  · have hn : j.val ≠ i.val := fun e => h (Fin.ext e)
    simp [flip,Function.update_of_ne h,pre,show j.val < i.val ↔ j.val < i.val+1 by omega]
theorem down (i : Bit k) : flip (pre (i.val+1)) i = pre i.val := by
  rw [← up i]; funext j
  by_cases h : j = i
  · subst j; simp [flip]
  · simp [flip,Function.update_of_ne h]
variable {J : Q k → ℝ} {F : Mem k → ℝ}
theorem cycle (g : UnitGain (sep J F)) (i : Fin k) :
    2*(F (pre (i.val+1))-F (pre i.val))+2 ≤ J (c i)-J (a i) ∧
    J (c i)-J (a i)+1 ≤ F (pre (i.val+2))-F (pre (i.val+1)) := by
  have u := g (a i) (pre (i.val+1)) (b i) (by simp [addr,pre,dest])
  have v := g (b i) (pre (i.val+1)) (c i) (by simp [addr,pre,dest])
  have z := g (c i) (pre (i.val+1)) (a i) (by simp [addr,pre,dest])
  simp only [addr,sep] at u v z
  erw [down i.castSucc] at u v
  erw [up i.succ] at z
  simp only [Fin.val_castSucc,Fin.val_succ] at *
  constructor <;> linarith
theorem marginal (g : UnitGain (sep J F)) (n : ℕ) (hn : n ≤ k) :
    w n ≤ F (pre (n+1))-F (pre n) := by
  induction n with
  | zero =>
    have u := g s (pre 0) s (by simp [addr,pre,dest])
    simp only [addr,sep] at u
    erw [up (0 : Bit k)] at u
    simp [w] at *
    linarith
  | succ n ih =>
    obtain ⟨u,v⟩ := cycle g ⟨n,hn⟩
    specialize ih (by omega)
    simp only [w,pow_succ] at *
    linarith

theorem total (g : UnitGain (sep J F)) (n : ℕ) (hn : n ≤ k+1) :
    4*2^n-4-3*(n:ℝ) ≤ F (pre n)-F (pre 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := marginal g n (by omega)
    specialize ih (by omega)
    simp only [w,pow_succ,Nat.cast_succ] at *
    linarith

theorem lower (hk : 3 ≤ k) (g : UnitGain (sep J F)) {v} (r : Span (sep J F) v) :
    price k ≤ v := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let i : Fin (n+1) := ⟨n,by omega⟩
  have t := r (c i) (pre (n+2)) (a i) (pre 0)
  have u := (cycle g i).1
  have m := marginal g n (by omega)
  have p := total g (n+2) (by omega)
  simp only [sep,price,w,pow_succ,Nat.cast_succ,i] at *
  linarith

theorem recW (n : ℕ) : w (n+1) = 2*w n + 3 := by unfold w; rw [pow_succ]; ring
theorem oneW (n : ℕ) : 1 ≤ w n := by
  induction n with
  | zero => norm_num [w]
  | succ n ih => rw [recW]; linarith
theorem bigW {n : ℕ} (h : 0 < n) : 5 ≤ w n := by
  cases n with
  | zero => omega
  | succ n => rw [recW]; linarith [oneW n]

theorem delta (x : Mem k) (i : Bit k) :
    field (flip x i) = field x + (if x i then -w i.val else w i.val) := by
  unfold field
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => if x j then w j.val else 0) (Finset.mem_univ i)]
  have e : (∑ j ∈ Finset.univ.erase i, if flip x i j then w j.val else 0) =
      ∑ j ∈ Finset.univ.erase i, if x j then w j.val else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [flip,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e]
  cases h : x i <;> simp [flip,h] <;> ring

theorem sumW (n : ℕ) : (∑ i : Fin n, w i.val) = 4*2^n-4-3*(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ,pow_succ]
    unfold w
    ring
theorem fieldBound (x y : Mem k) : field x - field y ≤ 4*2^(k+1)-4-3*((k+1:ℕ):ℝ) := by
  rw [← sumW]
  unfold field
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> linarith [oneW i.val]

def offset (n : ℕ) : ℝ := if n ≤ 1 then 2 else 0
def head : Q k → ℝ
| s => 0
| a i => offset i
| b i => offset i + w i + 1
| c i => offset i + 2*w i + 2
| d i => if i.val = 0 then 2 else 0

theorem edge (hk : 3 ≤ k) (q r : Q k) (t : Bool) (h : dest q t = some r) :
    head q + 1 ≤ head r + (if t then -w (addr q).val else w (addr q).val) := by
  have z : w 0 = 1 := by norm_num [w]
  cases q <;> cases t <;> simp [dest,show 0 < k by omega] at h
  all_goals try split at h <;> simp at h
  all_goals subst r; simp [head,addr,recW,z,offset]
  all_goals try linarith
  all_goals try exact oneW _
  case a.false i =>
    by_cases e : i.val = 0
    · norm_num [e,z]
    · have u := bigW (show 0 < i.val by omega)
      split_ifs <;> linarith
  case d.false.isFalse i _ =>
    have u := bigW (show 0 < i.val by omega)
    split_ifs <;> linarith

theorem gain (hk : 3 ≤ k) : UnitGain (sep (@head k) field) := by
  intro q x r h
  unfold sep
  rw [delta]
  linarith [edge hk q r _ h]

theorem monoW : Monotone w := by
  apply monotone_nat_of_le_succ
  intro n
  rw [recW]; linarith [oneW n]

theorem cap (hk : 3 ≤ k) (i : Fin k) :
    offset i + 2*w i + 2 ≤ w k - 1 := by
  have h := monoW (show i.val+1 ≤ k from i.isLt)
  rw [recW] at h
  unfold offset
  split
  · have t := monoW (show i.val+2 ≤ k by omega)
    rw [recW,recW] at t
    linarith [oneW i]
  · linarith

theorem headBound (hk : 3 ≤ k) (q : Q k) : 0 ≤ head q ∧ head q ≤ w k - 1 := by
  have u := bigW (show 0 < k by omega)
  cases q with
  | s => simp [head]; linarith
  | a i | b i | c i | d i =>
    have p := cap hk i
    have t := oneW i
    simp only [head,offset] at *
    split_ifs at * <;> constructor <;> linarith

theorem optimum (hk : 3 ≤ k) (v : ℝ) :
    (∃ (J : Q k → ℝ) (F : Mem k → ℝ), UnitGain (sep J F) ∧ Span (sep J F) v) ↔ price k ≤ v := by
  constructor
  · rintro ⟨_,_,g,r⟩; exact lower hk g r
  intro h
  refine ⟨head,field,gain hk,?_⟩
  intro q x r y
  have p := (headBound hk q).2
  have t := (headBound hk r).1
  have f := fieldBound x y
  simp only [sep,w,price,pow_succ,Nat.cast_add,Nat.cast_one] at *
  linarith

-- Giving every enabled D four units also works.
def fuel : Q k → Bool → ℕ
| s,false => 3
| s,true => 2
| a _,_ => 1
| b _,true => 3
| c _,false => 2
| d _,false => 4
| _,_ => 0

def cost (q : Q k) (x : Mem k) := fuel q (x (addr q))
theorem fuelCap (q : Q k) (t : Bool) : fuel q t ≤ 4 := by
  cases q <;> cases t <;> norm_num [fuel]

theorem drop (hk : 3 ≤ k) (q r : Q k) (x : Mem k)
    (h : dest q (x (addr q)) = some r) : cost r (flip x (addr q)) < cost q x := by
  unfold cost
  cases e : x (addr q) <;> rw [e] at h <;> cases q <;>
    simp [dest,show 0 < k by omega] at h
  all_goals try split at h <;> simp at h
  all_goals subst r; simp [addr] at e; simp [fuel,addr,flip,e]
  case false.d.isFalse i _ => cases Function.update x i.castSucc true (0 : Bit k) <;> norm_num
  case true.b i => cases Function.update x i.castSucc false i.succ <;> norm_num

theorem lengthBound (hk : 3 ≤ k) {q : Q k} {x n} (p : Run n q x) : n ≤ cost q x := by
  induction p with
  | nil => exact Nat.zero_le _
  | step h _ ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (drop hk _ _ _ h))

theorem four (hk : 3 ≤ k) : ∃ (q : Q k) (x : Mem k), Run 4 q x := by
  let l : Fin k := ⟨k-1,by omega⟩
  let f : Fin k := ⟨0,by omega⟩
  have ne : (0 : Bit k) ≠ l.castSucc := by simp [l,Fin.ext_iff]; omega
  refine ⟨d l,fun _ => false,.step (r := s) ?_ (.step (r := s) ?_
    (.step (r := a f) ?_ (.step (r := d f) ?_ (.nil _ _))))⟩
  · simp [dest,l,show ¬ k-1+1 < k by omega]
  all_goals simp [addr,flip,Function.update_of_ne ne,dest,show 0 < k by omega,f]

theorem active (hk : 3 ≤ k) :
    ∃ K : Q k → Bool → ℝ, UnitGain (fun q x => K q (x (addr q))) ∧
      Span (fun q x => K q (x (addr q))) 4 := by
  refine ⟨fun q t => -(fuel q t : ℝ),?_,?_⟩
  · intro q x r h
    have p : (cost r (flip x (addr q)) : ℝ) + 1 ≤ cost q x := by
      exact_mod_cast drop hk q r x h
    unfold cost at p
    linarith
  · intro q x r y
    have p : (cost r y : ℝ) ≤ 4 := by exact_mod_cast fuelCap r (y (addr r))
    unfold cost at p
    linarith [Nat.cast_nonneg (α := ℝ) (fuel q (x (addr q)))]

theorem runGain {R : Q k → Mem k → ℝ} (g : UnitGain R)
    {n q x} (p : Run n q x) : ∃ r y, R q x + n ≤ R r y := by
  induction p with
  | nil q x => exact ⟨q,x,by simp⟩
  | @step q x r n h _ ih =>
    obtain ⟨t,y,e⟩ := ih
    refine ⟨t,y,?_⟩
    rw [Nat.cast_succ]
    linarith [g q x r h]

theorem sharp (hk : 3 ≤ k) {R : Q k → Mem k → ℝ} {v}
    (g : UnitGain R) (h : Span R v) : 4 ≤ v := by
  obtain ⟨q,x,p⟩ := four hk
  obtain ⟨r,y,t⟩ := runGain g p
  norm_num at t
  linarith [h r y q x]

theorem longest (hk : 3 ≤ k) :
    (∃ (q : Q k) (x : Mem k), Run 4 q x) ∧
    ∀ (q : Q k) x n, Run n q x → n ≤ 4 :=
  ⟨four hk,fun q x _ p => le_trans (lengthBound hk p) (fuelCap q (x (addr q)))⟩

theorem forward (i : Fin k) : Path s (a i) := by
  obtain ⟨n,h⟩ := i
  induction n with
  | zero => exact .arc true (by simp [dest,h])
  | succ n ih =>
    let j : Fin k := ⟨n,by omega⟩
    exact .join (ih j.isLt) (.join (.arc false (r := d j) rfl)
      (.arc false (by simp [dest,j,h])))

theorem back (i : Fin k) : Path (a i) s := by
  refine .join (.arc false (r := d i) rfl) ?_
  by_cases h : i.val+1 < k
  · exact .join (.arc false (r := a ⟨_,h⟩) (by simp [dest,h])) (back ⟨_,h⟩)
  · exact .arc false (by simp [dest,h])
termination_by k-i.val
decreasing_by omega

theorem hub (q : Q k) : Path s q ∧ Path q s := by
  cases q with
  | s => exact ⟨.refl _,.refl _⟩
  | a i => exact ⟨forward i, back i⟩
  | b i => exact ⟨.join (forward i) (.arc true rfl),
      .join (.arc true (r := c i) rfl) (.join (.arc false rfl) (back i))⟩
  | c i => exact ⟨.join (forward i) (.join (.arc true (r := b i) rfl) (.arc true rfl)),
      .join (.arc false rfl) (back i)⟩
  | d i =>
    refine ⟨.join (forward i) (.arc false rfl),?_⟩
    by_cases h : i.val+1 < k
    · exact .join (.arc false (r := a ⟨_,h⟩) (by simp [dest,h])) (back ⟨_,h⟩)
    · exact .arc false (by simp [dest,h])

theorem connected (q r : Q k) : Path q r := .join (hub q).2 (hub r).1

-- Every upward edge has at least the canonical increment, even off the prefix chain.
theorem rise (g : UnitGain (sep J F)) (i : Bit k) (x : Mem k) (e : x i = false) :
    w i ≤ F (flip x i) - F x := by
  obtain ⟨n,h⟩ := i
  cases n with
  | zero =>
    change x 0 = false at e
    have t := g s x s (by simp [addr,e,dest])
    simp only [sep,addr] at t
    change w 0 ≤ F (flip x 0) - F x
    rw [show w 0 = 1 by norm_num [w]]
    linarith
  | succ n =>
    let j : Fin k := ⟨n,by omega⟩
    change x j.succ = false at e
    have t := g (c j) x (a j) (by simp [addr,e,dest])
    have u := (cycle g j).1
    have m := marginal g j (by omega)
    change w (j.val+1) ≤ F (flip x j.succ) - F x
    rw [recW]
    simp only [sep,addr] at t
    linarith

def mix (x y : Mem k) (n : ℕ) : Mem k := fun i => if i.val < n then y i else x i
theorem monoResidual (g : UnitGain (sep J F)) (x y : Mem k)
    (h : ∀ i, x i = true → y i = true) :
    F x - field x ≤ F y - field y := by
  have aux (n : ℕ) (hn : n ≤ k+1) :
      F x - field x ≤ F (mix x y n) - field (mix x y n) := by
    induction n with
    | zero => rw [show mix x y 0 = x by funext j; simp [mix]]
    | succ n ih =>
      specialize ih (by omega)
      let i : Bit k := ⟨n,hn⟩
      have other (j : Bit k) (ne : j ≠ i) : mix x y (n+1) j = mix x y n j := by
        have v : j.val ≠ n := fun e => ne (Fin.ext e)
        simp [mix,show j.val < n+1 ↔ j.val < n by omega]
      by_cases eq : x i = y i
      · have same : mix x y (n+1) = mix x y n := by
          funext j
          by_cases ne : j = i
          · subst j; simpa [mix,i] using eq.symm
          exact other j ne
        rwa [same]
      have b : x i = false ∧ y i = true := by
        specialize h i
        cases ex : x i <;> cases ey : y i <;> simp_all
      have e : mix x y n i = false := by simpa [mix,i] using b.1
      have step : mix x y (n+1) = flip (mix x y n) i := by
        funext j
        by_cases ne : j = i
        · subst j; rw [show mix x y (n+1) i = y i by simp [mix,i],b.2]; simp [flip,e]
        simp [flip,Function.update_of_ne ne,other j ne]
      rw [step,delta,ite_eq_right (by simp [e])]
      linarith [rise g i _ e]
  have last : mix x y (k+1) = y := by funext i; simp [mix,i.isLt]
  simpa only [last] using aux (k+1) le_rfl

theorem rigid (hk : 3 ≤ k) (g : UnitGain (sep J F)) (h : Span (sep J F) (price k)) :
    ∃ t, ∀ x, F x = t + field x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let i : Fin (n+1) := ⟨n,by omega⟩
  let lo : Mem (n+1) := fun _ => false
  let hi : Mem (n+1) := fun _ => true
  refine ⟨F lo - field lo,fun x => ?_⟩
  have a₁ := monoResidual g lo x (by simp [lo])
  have a₂ := monoResidual g x hi (by simp [hi])
  have t := h (c i) hi (a i) lo
  have u := (cycle g i).1
  have m := marginal g n (by omega)
  have z : field lo = 0 := by simp [lo,field]
  have p : field hi = 4*2^(n+2)-4-3*((n+2:ℕ):ℝ) := by simp [field,hi,sumW]; ring
  simp only [sep,price,w,pow_succ,Nat.cast_succ,i] at t u m p
  linarith

/-- The best score with access to the addressed bit matches the longest run.
The separated optimum ranges over all memory functions. -/
theorem separation (hk : 3 ≤ k) :
    (∀ v : ℝ, (∃ (J : Q k → ℝ) (F : Mem k → ℝ),
      UnitGain (sep J F) ∧ Span (sep J F) v) ↔ price k ≤ v) ∧
    (∃ (q : Q k) (x : Mem k), Run 4 q x) ∧
    (∀ (q : Q k) x n, Run n q x → n ≤ 4) ∧
    (∃ K : Q k → Bool → ℝ, UnitGain (fun q x => K q (x (addr q))) ∧
      Span (fun q x => K q (x (addr q))) 4) ∧
    (∀ (R : Q k → Mem k → ℝ) (v : ℝ), UnitGain R → Span R v → 4 ≤ v) ∧
    (∀ q r : Q k, Path q r) :=
  ⟨optimum hk, (longest hk).1, (longest hk).2, active hk, fun _ _ => sharp hk, connected⟩

/-- Equality fixes the memory function up to translation across control tables. -/
theorem rigidity (hk : 3 ≤ k) (J : Q k → ℝ) (F : Mem k → ℝ)
    (g : UnitGain (sep J F)) (h : Span (sep J F) (price k)) :
    ∃ t, ∀ x, F x = t + field x :=
  rigid hk g h
end Gap
namespace Small
open Matrix Module Function Finset
variable {I N : Type} [Fintype I] [Fintype N] {d : ℕ}

theorem hadamard (A : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ i, ∑ j, A i j ^ 2 ≤ 4) : |A.det| ≤ 2^d := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (A i)
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨by simp⟩
  have e : b.toBasis.toMatrix v = Aᵀ := by
    ext i j
    simp [Basis.toMatrix_apply,b,v]
  have u := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust' _ b, Basis.det_apply,e,det_transpose] at u
  refine u.trans ?_
  calc
    _ ≤ ∏ _i : Fin d, (2 : ℝ) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
      exact ⟨by norm_num,by norm_num [v,Real.norm_eq_abs,sq_abs]; exact h i⟩
    _ = _ := by simp

omit [Fintype I] in
theorem select (A : Matrix I N ℝ) (hd : A.rank = d) :
    ∃ f : Fin d → N, Injective f ∧
      LinearIndependent ℝ (A.submatrix id f).col ∧
      LinearMap.range (A.submatrix id f).mulVecLin = LinearMap.range A.mulVecLin := by
  classical
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent ℝ (Set.range A.col)
  have : Finite s := ((Set.finite_range A.col).subset hs).to_subtype
  let := Fintype.ofFinite s
  have card : Fintype.card s = d := by
    rw [← finrank_span_eq_card hi,Subtype.range_coe,he,finrank_span_range_col,hd]
  let e := (Fintype.equivFinOfCardEq card).symm
  choose f hf using fun i => hs (e i).property
  have eq : (A.submatrix id f).col = (Subtype.val : s → _) ∘ e := by
    funext i
    exact hf i
  have li : LinearIndependent ℝ (A.submatrix id f).col := eq ▸ hi.comp e e.injective
  refine ⟨f,?_,li,?_⟩
  · intro i j hij
    apply e.injective
    exact Subtype.ext ((hf i).symm.trans ((congrArg A.col hij).trans (hf j)))
  rw [range_mulVecLin,range_mulVecLin,eq,e.surjective.range_comp,Subtype.range_coe,he]

theorem cramerBound (A : Matrix (Fin d) (Fin d) ℝ)
    (hi : LinearIndependent ℝ A.row) (hz : ∀ i j, ∃ z : ℤ, A i j = z)
    (hs : ∀ i, ∑ j, A i j ^ 2 ≤ 3) (x : Fin d → ℝ) (hx : A *ᵥ x = 1) (j : Fin d) :
    |x j| ≤ 2^d := by
  have hn := ((isUnit_iff_isUnit_det A).mp (linearIndependent_row_iff_isUnit.mp hi)).ne_zero
  have hd : 1 ≤ |A.det| := by
    choose z h using hz
    let Z : Matrix (Fin d) (Fin d) ℤ := Matrix.of z
    have he : (Z.det : ℝ) = A.det := by
      change (Int.castRingHom ℝ) Z.det = _
      rw [RingHom.map_det]
      congr 1
      ext i k
      exact (h i k).symm
    have nz : Z.det ≠ 0 := by intro t; simp [t] at he; exact hn he.symm
    rw [← he,← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |Z.det| from Int.add_one_le_of_lt (abs_pos.mpr nz))
  have eq : (A.updateCol j 1).det = A.det * x j := by
    rw [← cramer_apply,← hx,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,
      smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
  have u : |(A.updateCol j 1).det| ≤ 2^d := by
    apply hadamard
    intro i
    calc
      _ ≤ ∑ k, (A i k ^ 2 + if k = j then (1:ℝ) else 0) := by
        apply sum_le_sum
        intro k _
        by_cases hk : k = j
        · subst k; simp; nlinarith [sq_nonneg (A i j)]
        · simp [hk,Matrix.updateCol_ne]
      _ ≤ 4 := by rw [sum_add_distrib]; simp; linarith [hs i]
  rw [eq,abs_mul] at u
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans u

-- At a feasible image with maximal tight set, no nonzero image direction
-- vanishes at every tight index.
theorem vertex (A : Matrix I N ℝ) (x : N → ℝ) (hx : 1 ≤ A *ᵥ x) :
    ∃ y : N → ℝ, 1 ≤ A *ᵥ y ∧ ∀ z : N → ℝ,
      (∀ i, (A *ᵥ y) i = 1 → (A *ᵥ z) i = 0) → A *ᵥ z = 0 := by
  classical
  let tight (y : N → ℝ) := {i | (A *ᵥ y) i = 1}
  let S := tight '' {y | 1 ≤ A *ᵥ y}
  obtain ⟨s,⟨y,hy,rfl⟩,hm⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite S) ⟨_,x,hx,rfl⟩
  change 1 ≤ A *ᵥ y at hy
  refine ⟨y,hy,?_⟩
  have pos (z : N → ℝ) (hz : ∀ i, (A *ᵥ y) i = 1 → (A *ᵥ z) i = 0)
      (k : I) : (A *ᵥ z) k ≤ 0 := by
    by_contra! hk
    let p := A *ᵥ y
    let v := A *ᵥ z
    let T := univ.filter (fun i => 0 < v i)
    obtain ⟨j,hj,hmin⟩ := exists_min_image T (fun i => (p i-1)/v i)
      ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
    have hj' := (mem_filter.mp hj).2
    let t := (p j-1)/v j
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hy j)) hj'.le
    let w := y - t • z
    have eq (i : I) : (A *ᵥ w) i = p i - t * v i := by
      simp [w,p,v,mulVec_sub,mulVec_smul]
    have hw : 1 ≤ A *ᵥ w := by
      intro i
      rw [eq,Pi.one_apply]
      have u : 1 ≤ p i := hy i
      by_cases e : 0 < v i
      · have l : t * v i ≤ p i - 1 :=
          (le_div_iff₀ e).mp (hmin i (mem_filter.mpr ⟨mem_univ _,e⟩))
        linarith
      · linarith [mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt e)]
    have inc : tight y ⊆ tight w := by
      intro i hi
      change (A *ᵥ w) i = 1
      rw [eq,show v i = 0 from hz i hi,mul_zero,sub_zero]
      exact hi
    have back : tight w ⊆ tight y := hm (j := tight w) ⟨w,hw,rfl⟩ inc
    have hit : j ∈ tight w := by
      change (A *ᵥ w) j = 1
      rw [eq,show t * v j = p j - 1 from div_mul_cancel₀ _ hj'.ne']
      ring
    exact hj'.ne' (hz j (back hit))
  intro z hz
  funext i
  have l := pos (-z) (by simpa [mulVec_neg] using hz) i
  simp only [mulVec_neg,Pi.neg_apply] at l
  exact le_antisymm (pos z hz i) (neg_nonpos.mp l)


theorem bounded (A : Matrix I N ℝ) (hz : ∀ i j, ∃ z : ℤ, A i j = z)
    (hs : ∀ i, ∑ j, A i j ^ 2 ≤ 3) (x : N → ℝ) (hx : 1 ≤ A *ᵥ x) :
    ∃ y : N → ℝ, 1 ≤ A *ᵥ y ∧ ∀ j, |y j| ≤ 2^A.rank := by
  classical
  obtain ⟨f,hf,li,hr⟩ := select A rfl
  let B := A.submatrix id f
  have mem : A *ᵥ x ∈ LinearMap.range B.mulVecLin := by
    rw [show B = _ from rfl,hr]
    exact ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := mem
  change B *ᵥ u = A *ᵥ x at hu
  obtain ⟨v,hv,kill⟩ := vertex B u (hu.symm ▸ hx)
  let T := {i : I // (B *ᵥ v) i = 1}
  let C := B.submatrix (Subtype.val : T → I) id
  have inj : Injective C.mulVec := by
    intro a b h
    apply (mulVec_injective_iff.mpr li)
    apply sub_eq_zero.mp
    rw [← mulVec_sub]
    apply kill
    intro i hi
    rw [mulVec_sub,Pi.sub_apply]
    exact sub_eq_zero.mpr (congrFun h ⟨i,hi⟩)
  have rankC : Cᵀ.rank = A.rank := by
    rw [rank_transpose,← finrank_span_range_col,
      finrank_span_eq_card (mulVec_injective_iff.mp inj),Fintype.card_fin]
  obtain ⟨g,_,rows,_⟩ := select Cᵀ rankC
  let D := C.submatrix g id
  have small (i) : ∑ j, D i j ^ 2 ≤ 3 := by
    let a := (g i).val
    calc
      _ = ∑ n ∈ univ.image f, A a n ^ 2 := (sum_image hf.injOn).symm
      _ ≤ ∑ n, A a n ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intros; exact sq_nonneg _)
      _ ≤ 3 := hs a
  have bound := cramerBound D rows (fun i j => hz (g i).val (f j)) small v
    (funext fun i => (g i).property)
  let y := extend f v (0 : N → ℝ)
  have outside (n : N) (hn : n ∉ Set.range f) : y n = 0 :=
    extend_apply' _ _ _ hn
  have same : A *ᵥ y = B *ᵥ v := by
    funext i
    symm
    apply Fintype.sum_of_injective f hf
    · intro n hn; rw [outside n hn,mul_zero]
    · intro j; rw [show y (f j) = v j from hf.extend_apply _ _ _]; rfl
  refine ⟨y,same.symm ▸ hv,fun j => ?_⟩
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [show y (f i) = v i from hf.extend_apply _ _ _]
    exact bound i
  rw [outside j hj,abs_zero]
  positivity

end Small

/-! General one-register Boolean rules. A rule applies on every background p. -/
namespace Binary
open Matrix Function Finset
variable {Q A : Type} [Fintype Q] [Fintype A] [DecidableEq A] [DecidableEq Q]
variable (rule : Q → A → Bool → Q → Bool → Prop)

abbrev Edge := {e : Q × A × Bool × Q × Bool //
  rule e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2}

def unitAt {X : Type} [DecidableEq X] (a j : X) : ℝ := if j = a then 1 else 0

def row (q : Q) (z : A) (i : Bool) (r : Q) (j : Bool) (n : Q ⊕ A) : ℝ :=
  unitAt (.inl r) n - unitAt (.inl q) n +
    ((if j then unitAt (.inr z) n else 0) - (if i then unitAt (.inr z) n else 0))

def gain : Matrix (Edge rule) (Q ⊕ A) ℝ := Matrix.of fun e =>
  row e.val.1 e.val.2.1 e.val.2.2.1 e.val.2.2.2.1 e.val.2.2.2.2

def bit (v : Q ⊕ A → ℝ) (z : A) (b : Bool) := if b then v (.inr z) else 0

def valid (J : Q → ℝ) (F : (A → Bool) → ℝ) :=
  ∀ q z i r j, rule q z i r j → ∀ p : A → Bool,
    J q + F (update p z i) + 1 ≤ J r + F (update p z j)

def total (f : A → Bool → ℝ) (p : A → Bool) := ∑ z, f z (p z)


omit [Fintype Q] [DecidableEq Q] in
theorem diff (f : A → Bool → ℝ) (p : A → Bool) (z : A) (i j : Bool) :
    total f (update p z j) - total f (update p z i) = f z j - f z i := by
  unfold total
  rw [← sum_sub_distrib,sum_eq_single z]
  · simp
  · intro b _ h; simp [h]
  · simp

omit [Fintype Q] [Fintype A] in
theorem integral (e : Edge rule) (n) : ∃ t : ℤ, gain rule e n = t := by
  rcases e with ⟨⟨q,z,i,r,j⟩,_⟩
  let u (a : Q ⊕ A) : ℤ := if n = a then 1 else 0
  refine ⟨u (.inl r) - u (.inl q) +
    ((if j then u (.inr z) else 0) - (if i then u (.inr z) else 0)),?_⟩
  simp [gain,row,unitAt,u,apply_ite (Int.cast : ℤ → ℝ)]

theorem sparse (e : Edge rule) : ∑ n, gain rule e n ^ 2 ≤ 3 := by
  rcases e with ⟨⟨q,z,i,r,j⟩,he⟩
  change ∑ n, row q z i r j n ^ 2 ≤ 3
  calc
    _ ≤ ∑ n : Q ⊕ A, (unitAt (.inl r) n + unitAt (.inl q) n + unitAt (.inr z) n) := by
      apply sum_le_sum
      intro n _
      cases n <;> simp [row,unitAt] <;> split_ifs <;> norm_num
    _ = 3 := by simp [sum_add_distrib,unitAt]; norm_num

theorem unitDot {X : Type} [Fintype X] [DecidableEq X] (a : X) (v : X → ℝ) :
    unitAt a ⬝ᵥ v = v a := by simp [dotProduct,unitAt]

theorem evalRow (q : Q) (z : A) (i : Bool) (r : Q) (j : Bool) (v : Q ⊕ A → ℝ) :
    row q z i r j ⬝ᵥ v = v (.inl r) - v (.inl q) + (bit v z j - bit v z i) := by
  have eq : row q z i r j = unitAt (.inl r) - unitAt (.inl q) +
      ((if j then unitAt (.inr z) else 0) - (if i then unitAt (.inr z) else 0)) := by
    cases i <;> cases j <;> rfl
  rw [eq]
  cases i <;> cases j <;> simp [add_dotProduct,sub_dotProduct,unitDot,bit]

theorem feasible (J : Q → ℝ) (F : (A → Bool) → ℝ) (h : valid rule J F) :
    ∃ v, 1 ≤ gain rule *ᵥ v := by
  -- One common background suffices to obtain feasible bit differences.
  let p : A → Bool := fun _ => false
  let v := Sum.elim J (fun z => F (update p z true) - F (update p z false))
  refine ⟨v,?_⟩
  rintro ⟨⟨q,z,i,r,j⟩,e⟩
  change 1 ≤ row q z i r j ⬝ᵥ v
  rw [evalRow]
  have t := h q z i r j e p
  cases i <;> cases j <;> simp [bit,v] <;> linarith

omit [Fintype Q] [DecidableEq A] [DecidableEq Q] in
theorem span (v : Q ⊕ A → ℝ) (L : ℝ) (hb : ∀ n, |v n| ≤ L)
    (q r : Q) (x y : A → Bool) :
    v (.inl q) + total (bit v) x - (v (.inl r) + total (bit v) y) ≤
      (Fintype.card A + 2 : ℝ) * L := by
  have h : total (bit v) x - total (bit v) y ≤ (Fintype.card A : ℝ) * L := by
    unfold total
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _z : A, L := by
        apply sum_le_sum
        intro z _
        obtain ⟨a,b⟩ := abs_le.mp (hb (.inr z))
        unfold bit
        split_ifs <;> linarith
      _ = _ := by simp
  linarith [(abs_le.mp (hb (.inl q))).2,(abs_le.mp (hb (.inl r))).1]

/-- Supporting bound for Boolean rules. The witness may use new control scores. -/
theorem upper (J : Q → ℝ) (F : (A → Bool) → ℝ) (h : valid rule J F) :
    (gain rule).rank ≤ Fintype.card Q + Fintype.card A ∧
    ∃ v : Q ⊕ A → ℝ, valid rule (fun q => v (.inl q)) (total (bit v)) ∧
      (∀ n, |v n| ≤ 2^(gain rule).rank) ∧
      ∀ q r x y, v (.inl q) + total (bit v) x - (v (.inl r) + total (bit v) y) ≤
        (Fintype.card A + 2 : ℝ) * 2^(gain rule).rank :=
  by
    classical
    obtain ⟨u,hu⟩ := feasible rule J F h
    obtain ⟨v,hv,hb⟩ := Small.bounded _ (integral rule) (sparse rule) u hu
    refine ⟨by simpa using (gain rule).rank_le_card_width,v,?_,hb,span v _ hb⟩
    intro q z i r j e p
    have t := hv ⟨(q,z,i,r,j),e⟩
    change 1 ≤ row q z i r j ⬝ᵥ v at t
    rw [evalRow] at t
    linarith [diff (bit v) p z i j]

end Binary

/-! Specialize the supporting bound to the four-move machine.
Adapted from the bridge in Claude Fable 5.2’s independent review. -/
namespace Gap

deriving instance DecidableEq, Fintype for Gap.Q

def rule (k : ℕ) : Q k → Bit k → Bool → Q k → Bool → Prop :=
  fun q z i r j => z = addr q ∧ dest q i = some r ∧ j = !i

theorem valid_iff {k : ℕ} (J : Q k → ℝ) (F : Mem k → ℝ) :
    UnitGain (sep J F) ↔ Binary.valid (rule k) J F := by
  constructor
  · rintro g q z i r j ⟨rfl, hd, rfl⟩ p
    have h := g q (Function.update p (addr q) i) r (by simpa using hd)
    simpa [sep, Gap.flip] using h
  · intro h q x r hd
    have t := h q (addr q) (x (addr q)) r (! x (addr q)) ⟨rfl, hd, rfl⟩ x
    simpa [sep, Gap.flip] using t

theorem card_Q (k : ℕ) : Fintype.card (Q k) = 4*k+1 := by
  have e : Q k ≃ Unit ⊕ (Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k) :=
    { toFun := fun q => match q with
        | .s => .inl () | .a i => .inr (.inl i) | .b i => .inr (.inr (.inl i))
        | .c i => .inr (.inr (.inr (.inl i))) | .d i => .inr (.inr (.inr (.inr i)))
      invFun := fun x => match x with
        | .inl _ => .s | .inr (.inl i) => .a i | .inr (.inr (.inl i)) => .b i
        | .inr (.inr (.inr (.inl i))) => .c i | .inr (.inr (.inr (.inr i))) => .d i
      left_inv := by intro q; cases q <;> rfl
      right_inv := by rintro (_|_|_|_|_) <;> rfl }
  rw [Fintype.card_congr e]; simp; omega

/-- The exact optimum satisfies the general rank bound on this same machine. -/
theorem familyBound {k : ℕ} (hk : 3 ≤ k) :
    price k ≤ ((k:ℝ)+3) * 2^(Binary.gain (rule k)).rank ∧
    (Binary.gain (rule k)).rank ≤ 5*k+2 := by
  obtain ⟨J, F, g, _⟩ := ((separation hk).1 (price k)).mpr le_rfl
  obtain ⟨hr, v, hv, _, hs⟩ := Binary.upper (rule k) J F ((valid_iff J F).mp g)
  refine ⟨?_, by have := hr; simp [card_Q] at this; omega⟩
  have g' : UnitGain (sep (fun q => v (.inl q)) (Binary.total (Binary.bit v))) := (valid_iff _ _).mpr hv
  have sp : Span (sep (fun q => v (.inl q)) (Binary.total (Binary.bit v)))
      (((k:ℝ)+3) * 2^(Binary.gain (rule k)).rank) := by
    intro q x r y
    have := hs q r x y
    simp only [sep]
    have c : (Fintype.card (Bit k) : ℝ) + 2 = (k:ℝ) + 3 := by simp; ring
    rw [c] at this; linarith
  exact ((separation hk).1 _).mp ⟨_, _, g', sp⟩

end Gap
