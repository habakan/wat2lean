import WasmCode.Machine

/-!
# Sound static type checker for memory-safe WebAssembly functions

A decidable type checker (`checkFunc`) that tracks slice permissions (`ptr id`, `len id`) and
non-emptiness refinements across structured control flow (`block`, `loop`, `if`), together with
a soundness proof (`checkFunc_sound`) guaranteeing that any well-typed function only writes
within its permitted slice bounds and never modifies memory outside them.
-/

namespace WasmCode.TypeCheck
open WasmCode

/-- Abstract type of a WebAssembly value. -/
inductive ValTy where
  | u32
  | const (v : Nat)
  | ptr (id : Nat)
  | len (id : Nat)
  | ptrPlus (id : Nat) (k : Nat)
  | lenMinus (id : Nat) (k : Nat)
  deriving DecidableEq, Repr

/-- Abstract typing state at a program point. -/
structure TyState where
  stack : List ValTy
  locals : List ValTy
  nonZero : List Nat
  deriving DecidableEq, Repr

/-- Target of a `br l` label (currently restricted to 0-result blocks). -/
structure Label where
  locals : List ValTy
  deriving DecidableEq, Repr

/-- Function-level type contract: parameter types and number of slice regions. -/
structure Contract where
  params : List ValTy
  slices : Nat
  deriving DecidableEq, Repr

def valTySub : ValTy → ValTy → Bool
  | _, .u32 => true
  | a, b => a == b

def localsSub (actual target : List ValTy) : Bool :=
  actual.length == target.length && (actual.zip target).all fun (a, b) => valTySub a b

/-- Advance slice `id` by one byte: `ptrPlus id 1 ↦ ptr id`, `lenMinus id 1 ↦ len id`.
    Stale references to the old cursor of slice `id` are degraded to `u32`. -/
def advanceValTy (id : Nat) : ValTy → ValTy
  | .ptr j => if j == id then .u32 else .ptr j
  | .len j => if j == id then .u32 else .len j
  | .ptrPlus j k => if j == id then (if k == 1 then .ptr id else .u32) else .ptrPlus j k
  | .lenMinus j k => if j == id then (if k == 1 then .len id else .u32) else .lenMinus j k
  | t => t

def localsCompat (nonZero : List Nat) (actual target : List ValTy) : Bool :=
  localsSub actual target ||
  nonZero.any fun id => localsSub (actual.map (advanceValTy id)) target

/-- Result of checking a sequence: `none` is a type error, `some none` is unreachable
    (all paths branched/returned), and `some (some st)` is normal fallthrough. -/
abbrev CheckRes := Option (Option TyState)

def checkEnd (target : List ValTy) : Option TyState → Bool
  | none => true
  | some st => st.stack.isEmpty && localsCompat st.nonZero st.locals target

def eraseStack (stack : List ValTy) : List ValTy :=
  stack.map fun _ => .u32

def refineNonZero (condTy : ValTy) (nz : List Nat) : List Nat :=
  match condTy with
  | .len id => id :: nz
  | _ => nz

def binResultTy (nonZero : List Nat) (op : BinOp) (a b : ValTy) : ValTy :=
  match op, a, b with
  | .add, .ptr id, .const 1 => if id ∈ nonZero then .ptrPlus id 1 else .u32
  | .add, .const 1, .ptr id => if id ∈ nonZero then .ptrPlus id 1 else .u32
  | .sub, .len id, .const 1 => if id ∈ nonZero then .lenMinus id 1 else .u32
  | _, _, _ => .u32

mutual
def checkInstrs (labels : List Label) : List Instr → TyState → CheckRes
  | [], st => some (some st)
  | i :: is, st =>
    match checkInstr labels i st with
    | none => none
    | some none => some none
    | some (some st') => checkInstrs labels is st'

def checkInstr (labels : List Label) : Instr → TyState → CheckRes
  | .const v, st =>
    some (some { st with stack := .const v.toNat :: st.stack })
  | .const64 _, st =>
    some (some { st with stack := .u32 :: st.stack })
  | .localGet i, st =>
    match st.locals[i]? with
    | some ty => some (some { st with stack := ty :: st.stack })
    | none => none
  | .localSet i, st =>
    match st.stack with
    | ty :: rest =>
      if i < st.locals.length then
        some (some { st with stack := rest, locals := st.locals.set i ty })
      else none
    | [] => none
  | .localTee i, st =>
    match st.stack with
    | ty :: _ =>
      if i < st.locals.length then
        some (some { st with locals := st.locals.set i ty })
      else none
    | [] => none
  | .drop, st =>
    match st.stack with
    | _ :: rest => some (some { st with stack := rest })
    | [] => none
  | .select, st =>
    match st.stack with
    | _ :: _ :: _ :: rest => some (some { st with stack := .u32 :: rest })
    | _ => none
  | .eqz, st =>
    match st.stack with
    | _ :: rest => some (some { st with stack := .u32 :: rest })
    | [] => none
  | .wrap, st =>
    match st.stack with
    | _ :: rest => some (some { st with stack := .u32 :: rest })
    | [] => none
  | .bin op, st =>
    match st.stack with
    | b :: a :: rest =>
      some (some { st with stack := binResultTy st.nonZero op a b :: rest })
    | _ => none
  | .divU, st =>
    match st.stack with
    | _ :: _ :: rest => some (some { st with stack := .u32 :: rest })
    | _ => none
  | .store8 0, st =>
    match st.stack with
    | _ :: .ptr id :: rest =>
      if id ∈ st.nonZero then some (some { st with stack := rest }) else none
    | _ => none
  | .load8u 0, st =>
    match st.stack with
    | .ptr id :: rest =>
      if id ∈ st.nonZero then some (some { st with stack := .u32 :: rest }) else none
    | _ => none
  | .load8s 0, st =>
    match st.stack with
    | .ptr id :: rest =>
      if id ∈ st.nonZero then some (some { st with stack := .u32 :: rest }) else none
    | _ => none
  | .fill, st =>
    match st.stack with
    | .len id :: _ :: .ptr id' :: rest =>
      if id == id' then some (some { st with stack := rest }) else none
    | _ => none
  | .copy, st =>
    match st.stack with
    | .len id :: _ :: .ptr id' :: rest =>
      if id == id' then some (some { st with stack := rest }) else none
    | _ => none
  | .br l, st =>
    match labels[l]? with
    | some lbl =>
      if localsCompat st.nonZero st.locals lbl.locals then some none else none
    | none => none
  | .brIf l, st =>
    match st.stack, labels[l]? with
    | _ :: rest, some lbl =>
      if localsCompat st.nonZero st.locals lbl.locals then
        some (some { st with stack := rest })
      else none
    | _, _ => none
  | .ret, _ => some none
  | .block 0 body, st =>
    let lbl : Label := ⟨st.locals⟩
    match checkInstrs (lbl :: labels) body { stack := [], locals := st.locals, nonZero := st.nonZero } with
    | none => none
    | some endSt =>
      if checkEnd st.locals endSt then
        some (some { stack := eraseStack st.stack, locals := st.locals, nonZero := [] })
      else none
  | .loop 0 body, st =>
    let lbl : Label := ⟨st.locals⟩
    match checkInstrs (lbl :: labels) body { stack := [], locals := st.locals, nonZero := [] } with
    | none => none
    | some endSt =>
      if checkEnd st.locals endSt then
        some (some { stack := eraseStack st.stack, locals := st.locals, nonZero := [] })
      else none
  | .if_ 0 thn els, st =>
    match st.stack with
    | condTy :: rest =>
      let lbl : Label := ⟨st.locals⟩
      let thnNz := refineNonZero condTy st.nonZero
      match checkInstrs (lbl :: labels) thn { stack := [], locals := st.locals, nonZero := thnNz },
            checkInstrs (lbl :: labels) els { stack := [], locals := st.locals, nonZero := st.nonZero } with
      | some endThn, some endEls =>
        if checkEnd st.locals endThn && checkEnd st.locals endEls then
          some (some { stack := eraseStack rest, locals := st.locals, nonZero := [] })
        else none
      | _, _ => none
    | [] => none
  | _, _ => none
end

def checkFunc (c : Contract) (fn : Func) : Bool :=
  let initLocals := c.params ++ List.replicate fn.locals .u32
  match checkInstrs [] fn.body { stack := [], locals := initLocals, nonZero := [] } with
  | some _ => true
  | none => false

/-! ## Runtime interpretation & soundness proof -/

/-- Original permitted memory range `[lo, hi)` for a slice. -/
structure SliceBounds where
  lo : Nat
  hi : Nat

/-- Runtime cursor of a slice within its permitted bounds. -/
structure SliceCursor where
  lo : Nat
  hi : Nat
  base : Nat
  rem : Nat

def SliceCursor.bounds (sc : SliceCursor) : SliceBounds := ⟨sc.lo, sc.hi⟩

def SliceCursor.wf (memSize : Nat) (sc : SliceCursor) : Prop :=
  sc.lo ≤ sc.base ∧ sc.base + sc.rem ≤ sc.hi ∧ sc.hi ≤ memSize ∧ memSize < 2 ^ 32

def SliceEnv := Nat → SliceCursor

def SliceEnv.wf (memSize : Nat) (env : SliceEnv) : Prop :=
  ∀ id, (env id).wf memSize

def SliceEnv.sameBounds (env env' : SliceEnv) : Prop :=
  ∀ id, (env' id).bounds = (env id).bounds

def InPerm (env : SliceEnv) (x : Nat) : Prop :=
  ∃ id, (env id).lo ≤ x ∧ x < (env id).hi

def MemPreserved (env : SliceEnv) (s s' : Store) : Prop :=
  s'.size = s.size ∧ ∀ x, ¬ InPerm env x → s'.mem x = s.mem x

theorem memPreserved_refl (env : SliceEnv) (s : Store) : MemPreserved env s s :=
  ⟨rfl, fun _ _ => rfl⟩

theorem memPreserved_trans {env : SliceEnv} {s1 s2 s3 : Store}
    (h1 : MemPreserved env s1 s2) (h2 : MemPreserved env s2 s3) : MemPreserved env s1 s3 :=
  ⟨h2.1.trans h1.1, fun x hx => (h2.2 x hx).trans (h1.2 x hx)⟩

theorem memPreserved_of_sameBounds {env env' : SliceEnv} {s s' : Store}
    (hb : env.sameBounds env') (hp : MemPreserved env' s s') : MemPreserved env s s' := by
  refine ⟨hp.1, fun x hx => hp.2 x ?_⟩
  intro ⟨id, hlo, hhi⟩
  have h := hb id
  simp only [SliceCursor.bounds, SliceBounds.mk.injEq] at h
  exact hx ⟨id, h.1 ▸ hlo, h.2 ▸ hhi⟩

def ValOk (env : SliceEnv) : ValTy → Nat → Prop
  | .u32, _ => True
  | .const k, v => v = k
  | .ptr id, v => v = (env id).base
  | .len id, v => v = (env id).rem
  | .ptrPlus id k, v => v = (env id).base + k
  | .lenMinus id k, v => v = (env id).rem - k

def ListOk (env : SliceEnv) (tys : List ValTy) (vals : List Nat) : Prop :=
  tys.length = vals.length ∧ ∀ (i : Nat) ty v, tys[i]? = some ty → vals[i]? = some v → ValOk env ty v

def NonZeroOk (env : SliceEnv) (nz : List Nat) : Prop :=
  ∀ id ∈ nz, 1 ≤ (env id).rem

def StateOk (env : SliceEnv) (st : TyState) (stack ls : List Nat) (s : Store) : Prop :=
  env.wf s.size ∧ ListOk env st.stack stack ∧ ListOk env st.locals ls ∧ NonZeroOk env st.nonZero

def OutOk (env0 : SliceEnv) (labels : List Label) (s0 : Store) (resTy : Option TyState) : Out → Prop
  | .trap => True
  | .ret _ _ s' => MemPreserved env0 s0 s'
  | .normal stack' ls' s' =>
    MemPreserved env0 s0 s' ∧
    ∃ st' env', resTy = some st' ∧ env0.sameBounds env' ∧ StateOk env' st' stack' ls' s'
  | .br l _ ls' s' =>
    MemPreserved env0 s0 s' ∧
    ∃ lbl env', labels[l]? = some lbl ∧ env0.sameBounds env' ∧ env'.wf s'.size ∧ ListOk env' lbl.locals ls'

private theorem listOk_nil (env : SliceEnv) : ListOk env [] [] :=
  ⟨rfl, fun _ _ _ h _ => by simp at h⟩

private theorem listOk_cons {env : SliceEnv} {ty : ValTy} {v : Nat} {tys : List ValTy} {vals : List Nat}
    (hv : ValOk env ty v) (h : ListOk env tys vals) : ListOk env (ty :: tys) (v :: vals) := by
  refine ⟨by simp [h.1], fun i ty' v' hty hval => ?_⟩
  cases i with
  | zero => simp at hty hval; subst hty hval; exact hv
  | succ i => exact h.2 i ty' v' hty hval

private theorem listOk_tail {env : SliceEnv} {ty : ValTy} {v : Nat} {tys : List ValTy} {vals : List Nat}
    (h : ListOk env (ty :: tys) (v :: vals)) : ValOk env ty v ∧ ListOk env tys vals := by
  refine ⟨h.2 0 ty v rfl rfl, ⟨by simpa using h.1, fun i ty' v' hty hval => h.2 (i + 1) ty' v' hty hval⟩⟩

private theorem listOk_set {env : SliceEnv} {tys : List ValTy} {vals : List Nat} {i : Nat} {ty : ValTy} {v : Nat}
    (h : ListOk env tys vals) (hv : ValOk env ty v) : ListOk env (tys.set i ty) (vals.set i v) := by
  refine ⟨by simp [h.1], fun j ty' v' hty hval => ?_⟩
  by_cases hji : j = i
  · subst hji
    rcases Nat.lt_or_ge j tys.length with hj | hge
    · have hj' : j < vals.length := h.1 ▸ hj
      rw [List.getElem?_set_self hj] at hty
      rw [List.getElem?_set_self hj'] at hval
      cases hty; cases hval; exact hv
    · have hlen : (tys.set j ty).length ≤ j := by simp; exact hge
      rw [List.getElem?_eq_none hlen] at hty
      cases hty
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hty hval
    exact h.2 j ty' v' hty hval

private theorem valTySub_sound {env : SliceEnv} {a b : ValTy} {v : Nat}
    (hsub : valTySub a b = true) (hv : ValOk env a v) : ValOk env b v := by
  cases b with
  | u32 => trivial
  | _ =>
    simp only [valTySub, beq_iff_eq] at hsub
    subst hsub; exact hv

private theorem localsSub_sound {env : SliceEnv} {actual target : List ValTy} {ls : List Nat}
    (hsub : localsSub actual target = true) (hok : ListOk env actual ls) : ListOk env target ls := by
  simp only [localsSub, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsub
  refine ⟨hsub.1.symm.trans hok.1, fun i ty v hty hval => ?_⟩
  rcases Nat.lt_or_ge i target.length with hi_t | hge
  · have hi : i < actual.length := by omega
    have hmem : (actual[i], target[i]) ∈ actual.zip target := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp⟩
    have hvs := hsub.2 (actual[i], target[i]) hmem
    have hty_eq : target[i] = ty := by
      rw [List.getElem?_eq_getElem hi_t] at hty
      exact Option.some.inj hty
    rw [← hty_eq]
    exact valTySub_sound hvs (hok.2 i actual[i] v (List.getElem?_eq_getElem hi) hval)
  · rw [List.getElem?_eq_none hge] at hty
    cases hty

private def advanceEnv (env : SliceEnv) (id : Nat) : SliceEnv :=
  fun j => if j = id then
    let sc := env id
    ⟨sc.lo, sc.hi, sc.base + 1, sc.rem - 1⟩
  else env j

private theorem advanceEnv_sameBounds (env : SliceEnv) (id : Nat) : env.sameBounds (advanceEnv env id) := by
  intro j
  simp only [advanceEnv, SliceCursor.bounds]
  split
  · next h => subst h; rfl
  · rfl

private theorem advanceEnv_wf {env : SliceEnv} {memSize id : Nat}
    (hwf : env.wf memSize) (hrem : 1 ≤ (env id).rem) : (advanceEnv env id).wf memSize := by
  intro j
  simp only [advanceEnv]
  split
  · next h =>
    subst h
    obtain ⟨h1, h2, h3, h4⟩ := hwf j
    exact ⟨by dsimp; omega, by dsimp; omega, h3, h4⟩
  · exact hwf j

private theorem advanceValTy_sound {env : SliceEnv} {id : Nat} {ty : ValTy} {v : Nat}
    (hv : ValOk env ty v) : ValOk (advanceEnv env id) (advanceValTy id ty) v := by
  cases ty with
  | u32 => trivial
  | const k => exact hv
  | ptr j =>
    simp only [advanceValTy]
    by_cases h : j = id
    · simp [h, ValOk]
    · simp [h, ValOk, advanceEnv] at *; exact hv
  | len j =>
    simp only [advanceValTy]
    by_cases h : j = id
    · simp [h, ValOk]
    · simp [h, ValOk, advanceEnv] at *; exact hv
  | ptrPlus j k =>
    simp only [advanceValTy]
    by_cases h : j = id
    · subst h
      by_cases hk : k = 1
      · subst hk; simpa [ValOk, advanceEnv] using hv
      · simp [hk, ValOk]
    · simp [h, ValOk, advanceEnv] at *; exact hv
  | lenMinus j k =>
    simp only [advanceValTy]
    by_cases h : j = id
    · subst h
      by_cases hk : k = 1
      · subst hk; simpa [ValOk, advanceEnv] using hv
      · simp [hk, ValOk]
    · simp [h, ValOk, advanceEnv] at *; exact hv

private theorem localsCompat_sound {env : SliceEnv} {nz : List Nat} {actual target : List ValTy}
    {ls : List Nat} {memSize : Nat}
    (hwf : env.wf memSize) (hnz : NonZeroOk env nz) (hok : ListOk env actual ls)
    (hc : localsCompat nz actual target = true) :
    ∃ env', env.sameBounds env' ∧ env'.wf memSize ∧ ListOk env' target ls := by
  simp only [localsCompat, Bool.or_eq_true, List.any_eq_true] at hc
  rcases hc with hsub | ⟨id, hid, hsub⟩
  · exact ⟨env, fun _ => rfl, hwf, localsSub_sound hsub hok⟩
  · refine ⟨advanceEnv env id, advanceEnv_sameBounds env id, advanceEnv_wf hwf (hnz id hid), ?_⟩
    apply localsSub_sound hsub
    refine ⟨by simp [hok.1], fun i ty v hty hval => ?_⟩
    rw [List.getElem?_map] at hty
    cases hget : actual[i]? with
    | none => simp [hget] at hty
    | some ty0 =>
      simp only [hget, Option.map_some, Option.some.injEq] at hty
      subst hty
      exact advanceValTy_sound (hok.2 i ty0 v hget hval)

private theorem write_preserves {env : SliceEnv} {s s' : Store} {id a : Nat} {bs : List UInt8}
    (hlo : (env id).lo ≤ a) (hhi : a + bs.length ≤ (env id).hi)
    (hw : s.write a bs = some s') : MemPreserved env s s' := by
  simp only [Store.write] at hw
  split at hw
  · cases hw
    refine ⟨rfl, fun x hx => ?_⟩
    have hnot : ¬(a ≤ x ∧ x < a + bs.length) := by
      intro ⟨h1, h2⟩
      exact hx ⟨id, by omega, by omega⟩
    simp [hnot]
  · cases hw

private theorem sameBounds_trans {e1 e2 e3 : SliceEnv}
    (h1 : e1.sameBounds e2) (h2 : e2.sameBounds e3) : e1.sameBounds e3 :=
  fun id => (h2 id).trans (h1 id)

private theorem listOk_erase (env env' : SliceEnv) {tys : List ValTy} {vals : List Nat}
    (h : ListOk env tys vals) : ListOk env' (eraseStack tys) vals := by
  refine ⟨by simp [eraseStack, h.1], fun i ty v hty _ => ?_⟩
  simp only [eraseStack, List.getElem?_map] at hty
  cases hget : tys[i]? with
  | none => simp [hget] at hty
  | some _ => simp only [hget, Option.map_some, Option.some.injEq] at hty; subst hty; trivial

private theorem checkEnd_sound {env : SliceEnv} {target : List ValTy} {s : Store}
    {endTy : Option TyState} {st' : TyState} {stack' ls : List Nat}
    (heq : endTy = some st') (hce : checkEnd target endTy = true)
    (hwf : env.wf s.size) (hst' : ListOk env st'.stack stack') (hnz : NonZeroOk env st'.nonZero)
    (hl : ListOk env st'.locals ls) :
    stack' = [] ∧ ∃ env', env.sameBounds env' ∧ env'.wf s.size ∧ ListOk env' target ls := by
  subst heq
  simp only [checkEnd, Bool.and_eq_true, List.isEmpty_iff] at hce
  have hnil : stack' = [] := by
    have hlen : stack'.length = 0 := by rw [← hst'.1, hce.1]; rfl
    exact List.eq_nil_of_length_eq_zero hlen
  exact ⟨hnil, localsCompat_sound hwf hnz hl hce.2⟩

private theorem binResultTy_sound {env : SliceEnv} {nz : List Nat} {op : BinOp}
    {ta tb : ValTy} {va vb memSize : Nat}
    (hwf : env.wf memSize) (hnz : NonZeroOk env nz)
    (hva : ValOk env ta va) (hvb : ValOk env tb vb) :
    ValOk env (binResultTy nz op ta tb) (op.eval va vb) := by
  cases op with
  | add =>
    cases ta with
    | ptr id =>
      cases tb with
      | const k =>
        cases k with
        | zero => trivial
        | succ k =>
          cases k with
          | zero =>
            simp only [binResultTy]
            split
            · next hmem =>
              have hrem := hnz id hmem
              obtain ⟨_, h2, h3, h4⟩ := hwf id
              simp only [ValOk] at hva hvb ⊢
              simp only [BinOp.eval, addW.spec, w32]
              subst hva hvb
              exact Nat.mod_eq_of_lt (by omega)
            · trivial
          | succ _ => trivial
      | _ => trivial
    | const k =>
      cases k with
      | zero => trivial
      | succ k =>
        cases k with
        | zero =>
          cases tb with
          | ptr id =>
            simp only [binResultTy]
            split
            · next hmem =>
              have hrem := hnz id hmem
              obtain ⟨_, h2, h3, h4⟩ := hwf id
              simp only [ValOk] at hva hvb ⊢
              simp only [BinOp.eval, addW.spec, w32]
              subst hva hvb
              rw [Nat.add_comm]
              exact Nat.mod_eq_of_lt (by omega)
            · trivial
          | _ => trivial
        | succ _ => trivial
    | _ => trivial
  | sub =>
    cases ta with
    | len id =>
      cases tb with
      | const k =>
        cases k with
        | zero => trivial
        | succ k =>
          cases k with
          | zero =>
            simp only [binResultTy]
            split
            · next hmem =>
              have hrem := hnz id hmem
              obtain ⟨_, h2, h3, h4⟩ := hwf id
              simp only [ValOk] at hva hvb ⊢
              simp only [BinOp.eval, subW.spec, w32]
              subst hva hvb
              have : (env id).rem + 2 ^ 32 - 1 = 2 ^ 32 + ((env id).rem - 1) := by omega
              rw [this, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt (by omega)
            · trivial
          | succ _ => trivial
      | _ => trivial
    | _ => trivial
  | _ => trivial

theorem check_sound (fs : Nat → Option Fn) : ∀ f,
    (∀ labels is st resTy env stack ls s,
      checkInstrs labels is st = some resTy →
      StateOk env st stack ls s →
      OutOk env labels s resTy (execInstrs fs f is stack ls s)) ∧
    (∀ labels i st resTy env stack ls s,
      checkInstr labels i st = some resTy →
      StateOk env st stack ls s →
      OutOk env labels s resTy (execInstr fs f i stack ls s))
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩
  | f + 1 => by
    have ih := check_sound fs f
    refine ⟨fun labels is st resTy env stack ls s hc hok => ?_,
            fun labels i st resTy env stack ls s hc hok => ?_⟩
    · cases is with
      | nil =>
        simp only [checkInstrs, Option.some.injEq] at hc
        subst hc
        exact ⟨memPreserved_refl env s, st, env, rfl, fun _ => rfl, hok⟩
      | cons i is =>
        simp only [checkInstrs] at hc
        cases hci : checkInstr labels i st with
        | none => simp [hci] at hc
        | some mid =>
          simp only [hci] at hc
          have hi := ih.2 labels i st mid env stack ls s hci hok
          simp only [execInstrs]
          cases he : execInstr fs f i stack ls s with
          | trap => trivial
          | ret st' ls' s' =>
            rw [he] at hi; exact hi
          | br l st' ls' s' =>
            rw [he] at hi; exact hi
          | normal stack1 ls1 s1 =>
            rw [he] at hi
            rcases hi with ⟨hp1, st1, env1, hmid, hb1, hok1⟩
            subst hmid
            simp only at hc ⊢
            have h2 := ih.1 labels is st1 resTy env1 stack1 ls1 s1 hc hok1
            cases he2 : execInstrs fs f is stack1 ls1 s1 with
            | trap => trivial
            | ret st2 ls2 s2 =>
              rw [he2] at h2
              exact memPreserved_trans hp1 (memPreserved_of_sameBounds hb1 h2)
            | br l st2 ls2 s2 =>
              rw [he2] at h2
              rcases h2 with ⟨hp2, lbl, env2, hlbl, hb2, hwf2, hl2⟩
              exact ⟨memPreserved_trans hp1 (memPreserved_of_sameBounds hb1 hp2),
                     lbl, env2, hlbl, sameBounds_trans hb1 hb2, hwf2, hl2⟩
            | normal stack2 ls2 s2 =>
              rw [he2] at h2
              rcases h2 with ⟨hp2, st2, env2, hres, hb2, hok2⟩
              exact ⟨memPreserved_trans hp1 (memPreserved_of_sameBounds hb1 hp2),
                     st2, env2, hres, sameBounds_trans hb1 hb2, hok2⟩
    · rcases hok with ⟨hwf, hst, hls, hnz⟩
      cases i with
      | const v =>
        simp only [checkInstr, Option.some.injEq] at hc
        subst hc
        exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
               hwf, listOk_cons rfl hst, hls, hnz⟩
      | const64 _ =>
        simp only [checkInstr, Option.some.injEq] at hc
        subst hc
        exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
               hwf, listOk_cons trivial hst, hls, hnz⟩
      | localGet idx =>
        simp only [checkInstr] at hc
        cases hget : st.locals[idx]? with
        | none => simp [hget] at hc
        | some ty =>
          simp only [hget, Option.some.injEq] at hc
          subst hc
          simp only [execInstr]
          cases hval : ls[idx]? with
          | none => trivial
          | some v =>
            exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
                   hwf, listOk_cons (hls.2 idx ty v hget hval) hst, hls, hnz⟩
      | localSet idx =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons ty rest =>
          simp only [hst_ty] at hc
          split at hc
          · simp only [Option.some.injEq] at hc; subst hc
            cases stack with
            | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
            | cons v vs =>
              rw [hst_ty] at hst
              obtain ⟨hv, hrest⟩ := listOk_tail hst
              simp only [execInstr]
              split
              · exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
                       hwf, hrest, listOk_set hls hv, hnz⟩
              · trivial
          · simp at hc
      | localTee idx =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons ty rest =>
          simp only [hst_ty] at hc
          split at hc
          · simp only [Option.some.injEq] at hc; subst hc
            cases stack with
            | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
            | cons v vs =>
              rw [hst_ty] at hst
              obtain ⟨hv, hrest⟩ := listOk_tail hst
              simp only [execInstr]
              split
              · exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
                       hwf, listOk_cons hv hrest, listOk_set hls hv, hnz⟩
              · trivial
          · simp at hc
      | drop =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons ty rest =>
          simp only [hst_ty, Option.some.injEq] at hc; subst hc
          cases stack with
          | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
          | cons v vs =>
            rw [hst_ty] at hst
            obtain ⟨_, hrest⟩ := listOk_tail hst
            exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl, hwf, hrest, hls, hnz⟩
      | select =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons tc rest1 =>
          cases rest1 with
          | nil => simp [hst_ty] at hc
          | cons tb rest2 =>
            cases rest2 with
            | nil => simp [hst_ty] at hc
            | cons ta rest =>
              simp only [hst_ty, Option.some.injEq] at hc; subst hc
              cases stack with
              | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
              | cons vc vs1 =>
                cases vs1 with
                | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                | cons vb vs2 =>
                  cases vs2 with
                  | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                  | cons va vs =>
                    rw [hst_ty] at hst
                    obtain ⟨_, hst1⟩ := listOk_tail hst
                    obtain ⟨_, hst2⟩ := listOk_tail hst1
                    obtain ⟨_, hrest⟩ := listOk_tail hst2
                    exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
                           hwf, listOk_cons trivial hrest, hls, hnz⟩
      | eqz =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons ty rest =>
          simp only [hst_ty, Option.some.injEq] at hc; subst hc
          cases stack with
          | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
          | cons v vs =>
            rw [hst_ty] at hst
            obtain ⟨_, hrest⟩ := listOk_tail hst
            exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
                   hwf, listOk_cons trivial hrest, hls, hnz⟩
      | wrap =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons ty rest =>
          simp only [hst_ty, Option.some.injEq] at hc; subst hc
          cases stack with
          | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
          | cons v vs =>
            rw [hst_ty] at hst
            obtain ⟨_, hrest⟩ := listOk_tail hst
            exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
                   hwf, listOk_cons trivial hrest, hls, hnz⟩
      | bin op =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons tb rest1 =>
          cases rest1 with
          | nil => simp [hst_ty] at hc
          | cons ta rest =>
            simp only [hst_ty, Option.some.injEq] at hc; subst hc
            cases stack with
            | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
            | cons vb vs1 =>
              cases vs1 with
              | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
              | cons va vs =>
                rw [hst_ty] at hst
                obtain ⟨hvb, hst1⟩ := listOk_tail hst
                obtain ⟨hva, hrest⟩ := listOk_tail hst1
                exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl, hwf,
                       listOk_cons (binResultTy_sound hwf hnz hva hvb) hrest, hls, hnz⟩
      | divU =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons tb rest1 =>
          cases rest1 with
          | nil => simp [hst_ty] at hc
          | cons ta rest =>
            simp only [hst_ty, Option.some.injEq] at hc; subst hc
            cases stack with
            | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
            | cons vb vs1 =>
              cases vs1 with
              | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
              | cons va vs =>
                rw [hst_ty] at hst
                obtain ⟨_, hst1⟩ := listOk_tail hst
                obtain ⟨_, hrest⟩ := listOk_tail hst1
                simp only [execInstr]
                split
                · trivial
                · exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
                         hwf, listOk_cons trivial hrest, hls, hnz⟩
      | store8 o =>
        cases o with
        | succ _ => simp [checkInstr] at hc
        | zero =>
          simp only [checkInstr] at hc
          cases hst_ty : st.stack with
          | nil => simp [hst_ty] at hc
          | cons tv rest1 =>
            cases rest1 with
            | nil => simp [hst_ty] at hc
            | cons ta rest =>
              cases ta <;> try (simp [hst_ty] at hc)
              next id =>
                rcases hc with ⟨hmem, rfl⟩
                cases stack with
                | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                | cons vv vs1 =>
                  cases vs1 with
                  | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                  | cons va vs =>
                    rw [hst_ty] at hst
                    obtain ⟨_, hst1⟩ := listOk_tail hst
                    obtain ⟨hva, hrest⟩ := listOk_tail hst1
                    simp only [execInstr, Out.ofWrite, Nat.add_zero]
                    cases hw : s.write va (bytesLE vv 1) with
                    | none => trivial
                    | some s' =>
                      have hrem := hnz id hmem
                      obtain ⟨h1, h2, _, _⟩ := hwf id
                      simp only [ValOk] at hva
                      have hp : MemPreserved env s s' :=
                        write_preserves (id := id) (by omega) (by simp [bytesLE]; omega) hw
                      exact ⟨hp, _, env, rfl, fun _ => rfl,
                             hp.1 ▸ hwf, hrest, hls, hnz⟩
      | load8u o =>
        cases o with
        | succ _ => simp [checkInstr] at hc
        | zero =>
          simp only [checkInstr] at hc
          cases hst_ty : st.stack with
          | nil => simp [hst_ty] at hc
          | cons ta rest =>
            cases ta <;> try (simp [hst_ty] at hc)
            next id =>
              rcases hc with ⟨_, rfl⟩
              cases stack with
              | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
              | cons va vs =>
                rw [hst_ty] at hst
                obtain ⟨_, hrest⟩ := listOk_tail hst
                simp only [execInstr, Out.ofLoad]
                cases load s.m (va + 0) 1 with
                | none => trivial
                | some v =>
                  exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
                         hwf, listOk_cons trivial hrest, hls, hnz⟩
      | load8s o =>
        cases o with
        | succ _ => simp [checkInstr] at hc
        | zero =>
          simp only [checkInstr] at hc
          cases hst_ty : st.stack with
          | nil => simp [hst_ty] at hc
          | cons ta rest =>
            cases ta <;> try (simp [hst_ty] at hc)
            next id =>
              rcases hc with ⟨_, rfl⟩
              cases stack with
              | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
              | cons va vs =>
                rw [hst_ty] at hst
                obtain ⟨_, hrest⟩ := listOk_tail hst
                simp only [execInstr, Out.ofLoad]
                cases (load s.m (va + 0) 1).map fun v => if v < 128 then v else v + 2 ^ 32 - 256 with
                | none => trivial
                | some v =>
                  exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl,
                         hwf, listOk_cons trivial hrest, hls, hnz⟩
      | fill =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons tn rest1 =>
          cases tn <;> try (simp [hst_ty] at hc)
          next id =>
            cases rest1 with
            | nil => simp at hc
            | cons tv rest2 =>
              cases rest2 with
              | nil => simp at hc
              | cons td rest =>
                cases td <;> try (simp at hc)
                next id' =>
                  rcases hc with ⟨rfl, rfl⟩
                  cases stack with
                  | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                  | cons vn vs1 =>
                    cases vs1 with
                    | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                    | cons vv vs2 =>
                      cases vs2 with
                      | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                      | cons vd vs =>
                        rw [hst_ty] at hst
                        obtain ⟨hvn, hst1⟩ := listOk_tail hst
                        obtain ⟨_, hst2⟩ := listOk_tail hst1
                        obtain ⟨hvd, hrest⟩ := listOk_tail hst2
                        simp only [execInstr, Out.ofWrite]
                        cases hw : s.write vd (List.replicate vn (UInt8.ofNat vv)) with
                        | none => trivial
                        | some s' =>
                          obtain ⟨h1, h2, _, _⟩ := hwf id
                          simp only [ValOk] at hvn hvd
                          have hp : MemPreserved env s s' :=
                            write_preserves (id := id) (by omega) (by simp; omega) hw
                          exact ⟨hp, _, env, rfl, fun _ => rfl,
                                 hp.1 ▸ hwf, hrest, hls, hnz⟩
      | copy =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons tn rest1 =>
          cases tn <;> try (simp [hst_ty] at hc)
          next id =>
            cases rest1 with
            | nil => simp at hc
            | cons ts rest2 =>
              cases rest2 with
              | nil => simp at hc
              | cons td rest =>
                cases td <;> try (simp at hc)
                next id' =>
                  rcases hc with ⟨rfl, rfl⟩
                  cases stack with
                  | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                  | cons vn vs1 =>
                    cases vs1 with
                    | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                    | cons vsrc vs2 =>
                      cases vs2 with
                      | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                      | cons vd vs =>
                        rw [hst_ty] at hst
                        obtain ⟨hvn, hst1⟩ := listOk_tail hst
                        obtain ⟨_, hst2⟩ := listOk_tail hst1
                        obtain ⟨hvd, hrest⟩ := listOk_tail hst2
                        simp only [execInstr]
                        split
                        · simp only [Out.ofWrite]
                          cases hw : s.write vd ((List.range vn).map fun k => s.mem (vsrc + k)) with
                          | none => trivial
                          | some s' =>
                            obtain ⟨h1, h2, _, _⟩ := hwf id
                            simp only [ValOk] at hvn hvd
                            have hp : MemPreserved env s s' :=
                              write_preserves (id := id) (by omega) (by simp; omega) hw
                            exact ⟨hp, _, env, rfl, fun _ => rfl,
                                   hp.1 ▸ hwf, hrest, hls, hnz⟩
                        · trivial
      | br l =>
        simp only [checkInstr] at hc
        cases hlbl : labels[l]? with
        | none => simp [hlbl] at hc
        | some lbl =>
          simp only [hlbl] at hc
          split at hc
          · next hcomp =>
            simp only [Option.some.injEq] at hc; subst hc
            obtain ⟨env', hb, hwf', hl'⟩ := localsCompat_sound hwf hnz hls hcomp
            exact ⟨memPreserved_refl env s, lbl, env', hlbl, hb, hwf', hl'⟩
          · simp at hc
      | brIf l =>
        simp only [checkInstr] at hc
        cases hst_ty : st.stack with
        | nil => simp [hst_ty] at hc
        | cons tc rest =>
          cases hlbl : labels[l]? with
          | none => simp [hst_ty, hlbl] at hc
          | some lbl =>
            simp only [hst_ty, hlbl] at hc
            split at hc
            · next hcomp =>
              simp only [Option.some.injEq] at hc; subst hc
              cases stack with
              | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
              | cons vc vs =>
                rw [hst_ty] at hst
                obtain ⟨_, hrest⟩ := listOk_tail hst
                simp only [execInstr]
                split
                · obtain ⟨env', hb, hwf', hl'⟩ := localsCompat_sound hwf hnz hls hcomp
                  exact ⟨memPreserved_refl env s, lbl, env', hlbl, hb, hwf', hl'⟩
                · exact ⟨memPreserved_refl env s, _, env, rfl, fun _ => rfl, hwf, hrest, hls, hnz⟩
            · simp at hc
      | ret =>
        simp only [checkInstr, Option.some.injEq] at hc; subst hc
        exact memPreserved_refl env s
      | block r body =>
        cases r with
        | succ _ => simp [checkInstr] at hc
        | zero =>
          simp only [checkInstr] at hc
          cases hcb : checkInstrs (⟨st.locals⟩ :: labels) body { stack := [], locals := st.locals, nonZero := st.nonZero } with
          | none => simp [hcb] at hc
          | some endSt =>
            simp only [hcb] at hc
            split at hc
            · next hce =>
              simp only [Option.some.injEq] at hc; subst hc
              have hb := ih.1 (⟨st.locals⟩ :: labels) body { stack := [], locals := st.locals, nonZero := st.nonZero }
                endSt env [] ls s hcb ⟨hwf, listOk_nil env, hls, hnz⟩
              simp only [execInstr]
              cases he : execInstrs fs f body [] ls s with
              | trap => trivial
              | ret st' ls' s' =>
                rw [he] at hb; exact hb
              | normal stack' ls' s' =>
                rw [he] at hb
                rcases hb with ⟨hp, st', env', hend, hsb, hwf', hst', hl', hnz'⟩
                obtain ⟨hnil, env'', hsb2, hwf'', hl''⟩ := checkEnd_sound hend hce hwf' hst' hnz' hl'
                subst hnil
                simp only [Out.leave, List.nil_append]
                exact ⟨hp, _, env'', rfl, sameBounds_trans hsb hsb2, hwf'',
                       listOk_erase env env'' hst, hl'', fun _ h => by simp at h⟩
              | br l stack' ls' s' =>
                rw [he] at hb
                rcases hb with ⟨hp, lbl, env', hlbl, hsb, hwf', hl'⟩
                cases l with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hlbl
                  subst hlbl
                  simp only [Out.leave, List.take_zero, List.nil_append]
                  exact ⟨hp, _, env', rfl, hsb, hwf', listOk_erase env env' hst, hl', fun _ h => by simp at h⟩
                | succ l =>
                  simp only [List.getElem?_cons_succ] at hlbl
                  exact ⟨hp, lbl, env', hlbl, hsb, hwf', hl'⟩
            · simp at hc
      | loop r body =>
        cases r with
        | succ _ => simp [checkInstr] at hc
        | zero =>
          simp only [checkInstr] at hc
          cases hcb : checkInstrs (⟨st.locals⟩ :: labels) body { stack := [], locals := st.locals, nonZero := [] } with
          | none => simp [hcb] at hc
          | some endSt =>
            simp only [hcb] at hc
            split at hc
            · next hce =>
              simp only [Option.some.injEq] at hc; subst hc
              have hb := ih.1 (⟨st.locals⟩ :: labels) body { stack := [], locals := st.locals, nonZero := [] }
                endSt env [] ls s hcb ⟨hwf, listOk_nil env, hls, fun _ h => by simp at h⟩
              simp only [execInstr]
              cases he : execInstrs fs f body [] ls s with
              | trap => trivial
              | ret st' ls' s' =>
                rw [he] at hb; exact hb
              | normal stack' ls' s' =>
                rw [he] at hb
                rcases hb with ⟨hp, st', env', hend, hsb, hwf', hst', hl', hnz'⟩
                obtain ⟨hnil, env'', hsb2, hwf'', hl''⟩ := checkEnd_sound hend hce hwf' hst' hnz' hl'
                subst hnil
                simp only [Out.leave, List.nil_append]
                exact ⟨hp, _, env'', rfl, sameBounds_trans hsb hsb2, hwf'',
                       listOk_erase env env'' hst, hl'', fun _ h => by simp at h⟩
              | br l stack' ls' s' =>
                rw [he] at hb
                rcases hb with ⟨hp, lbl, env', hlbl, hsb, hwf', hl'⟩
                cases l with
                | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hlbl
                  subst hlbl
                  simp only
                  have hloop_chk : checkInstr labels (.loop 0 body) { stack := eraseStack st.stack, locals := st.locals, nonZero := [] } =
                      some (some { stack := eraseStack st.stack, locals := st.locals, nonZero := [] }) := by
                    simp [checkInstr, hcb, hce, eraseStack]
                  have hrec := ih.2 labels (.loop 0 body) { stack := eraseStack st.stack, locals := st.locals, nonZero := [] }
                    (some { stack := eraseStack st.stack, locals := st.locals, nonZero := [] }) env' stack ls' s'
                    hloop_chk ⟨hwf', listOk_erase env env' hst, hl', fun _ h => by simp at h⟩
                  cases hre : execInstr fs f (.loop 0 body) stack ls' s' with
                  | trap => trivial
                  | ret _ _ _ =>
                    rw [hre] at hrec
                    exact memPreserved_trans hp (memPreserved_of_sameBounds hsb hrec)
                  | br l' _ _ _ =>
                    rw [hre] at hrec
                    rcases hrec with ⟨hp2, lbl2, env2, hlbl2, hsb2, hwf2, hl2⟩
                    exact ⟨memPreserved_trans hp (memPreserved_of_sameBounds hsb hp2),
                           lbl2, env2, hlbl2, sameBounds_trans hsb hsb2, hwf2, hl2⟩
                  | normal _ _ _ =>
                    rw [hre] at hrec
                    rcases hrec with ⟨hp2, st2, env2, hres2, hsb2, hok2⟩
                    exact ⟨memPreserved_trans hp (memPreserved_of_sameBounds hsb hp2),
                           st2, env2, hres2, sameBounds_trans hsb hsb2, hok2⟩
                | succ l =>
                  simp only [List.getElem?_cons_succ] at hlbl
                  exact ⟨hp, lbl, env', hlbl, hsb, hwf', hl'⟩
            · simp at hc
      | if_ r thn els =>
        cases r with
        | succ _ => simp [checkInstr] at hc
        | zero =>
          simp only [checkInstr] at hc
          cases hst_ty : st.stack with
          | nil => simp [hst_ty] at hc
          | cons condTy rest =>
            simp only [hst_ty] at hc
            cases hct : checkInstrs (⟨st.locals⟩ :: labels) thn
                { stack := [], locals := st.locals, nonZero := refineNonZero condTy st.nonZero } with
            | none => simp [hct] at hc
            | some endThn =>
              cases hce_e : checkInstrs (⟨st.locals⟩ :: labels) els
                  { stack := [], locals := st.locals, nonZero := st.nonZero } with
              | none => simp [hct, hce_e] at hc
              | some endEls =>
                simp only [hct, hce_e] at hc
                split at hc
                · next hboth =>
                  simp only [Bool.and_eq_true] at hboth
                  simp only [Option.some.injEq] at hc; subst hc
                  cases stack with
                  | nil => have hlen := hst.1; rw [hst_ty] at hlen; simp at hlen
                  | cons c vs =>
                    rw [hst_ty] at hst
                    obtain ⟨hvc, hrest⟩ := listOk_tail hst
                    simp only [execInstr]
                    split
                    · next hc0 =>
                      have hthnNz : NonZeroOk env (refineNonZero condTy st.nonZero) := by
                        intro id hid
                        cases condTy with
                        | len cid =>
                          simp only [refineNonZero, List.mem_cons] at hid
                          rcases hid with rfl | hmem
                          · simp only [ValOk] at hvc; omega
                          · exact hnz id hmem
                        | _ => exact hnz id hid
                      have hb := ih.1 (⟨st.locals⟩ :: labels) thn _ endThn env [] ls s hct ⟨hwf, listOk_nil env, hls, hthnNz⟩
                      cases he : execInstrs fs f thn [] ls s with
                      | trap => trivial
                      | ret _ _ _ => rw [he] at hb; exact hb
                      | normal _ ls' s' =>
                        rw [he] at hb
                        rcases hb with ⟨hp, st', env', hend, hsb, hwf', hst', hl', hnz'⟩
                        obtain ⟨hnil, env'', hsb2, hwf'', hl''⟩ := checkEnd_sound hend hboth.1 hwf' hst' hnz' hl'
                        subst hnil
                        simp only [Out.leave, List.nil_append]
                        exact ⟨hp, _, env'', rfl, sameBounds_trans hsb hsb2, hwf'',
                               listOk_erase env env'' hrest, hl'', fun _ h => by simp at h⟩
                      | br l _ ls' s' =>
                        rw [he] at hb
                        rcases hb with ⟨hp, lbl, env', hlbl, hsb, hwf', hl'⟩
                        cases l with
                        | zero =>
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hlbl
                          subst hlbl
                          simp only [Out.leave, List.take_zero, List.nil_append]
                          exact ⟨hp, _, env', rfl, hsb, hwf', listOk_erase env env' hrest, hl', fun _ h => by simp at h⟩
                        | succ l =>
                          simp only [List.getElem?_cons_succ] at hlbl
                          exact ⟨hp, lbl, env', hlbl, hsb, hwf', hl'⟩
                    · have hb := ih.1 (⟨st.locals⟩ :: labels) els _ endEls env [] ls s hce_e ⟨hwf, listOk_nil env, hls, hnz⟩
                      cases he : execInstrs fs f els [] ls s with
                      | trap => trivial
                      | ret _ _ _ => rw [he] at hb; exact hb
                      | normal _ ls' s' =>
                        rw [he] at hb
                        rcases hb with ⟨hp, st', env', hend, hsb, hwf', hst', hl', hnz'⟩
                        obtain ⟨hnil, env'', hsb2, hwf'', hl''⟩ := checkEnd_sound hend hboth.2 hwf' hst' hnz' hl'
                        subst hnil
                        simp only [Out.leave, List.nil_append]
                        exact ⟨hp, _, env'', rfl, sameBounds_trans hsb hsb2, hwf'',
                               listOk_erase env env'' hrest, hl'', fun _ h => by simp at h⟩
                      | br l _ ls' s' =>
                        rw [he] at hb
                        rcases hb with ⟨hp, lbl, env', hlbl, hsb, hwf', hl'⟩
                        cases l with
                        | zero =>
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hlbl
                          subst hlbl
                          simp only [Out.leave, List.take_zero, List.nil_append]
                          exact ⟨hp, _, env', rfl, hsb, hwf', listOk_erase env env' hrest, hl', fun _ h => by simp at h⟩
                        | succ l =>
                          simp only [List.getElem?_cons_succ] at hlbl
                          exact ⟨hp, lbl, env', hlbl, hsb, hwf', hl'⟩
                · simp at hc
      | _ => simp [checkInstr] at hc

private theorem listOk_append_u32 {env : SliceEnv} {tys : List ValTy} {vals : List Nat} {n : Nat}
    (h : ListOk env tys vals) :
    ListOk env (tys ++ List.replicate n .u32) (vals ++ List.replicate n 0) := by
  refine ⟨by simp [h.1], fun i ty v hty hval => ?_⟩
  by_cases hi : i < tys.length
  · rw [List.getElem?_append_left hi] at hty
    rw [List.getElem?_append_left (h.1 ▸ hi)] at hval
    exact h.2 i ty v hty hval
  · have hge : tys.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_append_right hge] at hty
    by_cases hlt : i - tys.length < n
    · rw [List.getElem?_replicate] at hty
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hty
      subst hty; trivial
    · rw [List.getElem?_replicate] at hty
      simp [hlt] at hty

/-- Soundness for a whole function: any function passing `checkFunc` preserves all memory outside
    the permitted slices in `env`, for every fuel `f` and every store `s` satisfying the contract. -/
theorem checkFunc_sound {c : Contract} {fn : Func} (hchk : checkFunc c fn = true)
    (fs : Nat → Option Fn) (f : Nat) (env : SliceEnv) (args : List Nat) (s : Store)
    (hwf : env.wf s.size) (hargs : ListOk env c.params args) :
    match execInstrs fs f fn.body [] (args ++ List.replicate fn.locals 0) s with
    | .normal _ _ s' | .br _ _ _ s' | .ret _ _ s' => MemPreserved env s s'
    | .trap => True := by
  simp only [checkFunc] at hchk
  cases h : checkInstrs [] fn.body { stack := [], locals := c.params ++ List.replicate fn.locals .u32, nonZero := [] } with
  | none => simp [h] at hchk
  | some resTy =>
    have hok : StateOk env { stack := [], locals := c.params ++ List.replicate fn.locals .u32, nonZero := [] }
        [] (args ++ List.replicate fn.locals 0) s :=
      ⟨hwf, listOk_nil env, listOk_append_u32 hargs, fun _ hx => by simp at hx⟩
    have hout := (check_sound fs f).1 [] fn.body _ resTy env [] _ s h hok
    cases he : execInstrs fs f fn.body [] (args ++ List.replicate fn.locals 0) s with
    | trap => trivial
    | ret _ _ _ => rw [he] at hout; exact hout
    | normal _ _ _ => rw [he] at hout; exact hout.1
    | br _ _ _ _ => rw [he] at hout; exact hout.1

end WasmCode.TypeCheck
