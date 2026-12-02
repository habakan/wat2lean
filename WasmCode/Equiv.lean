import WasmCode.Wipe
import WasmCode.TypeCheck

/-!
# Functional equivalence between WebAssembly functions

Defines precondition-guarded functional equivalence (`FuncEquiv`) on `WasmCode.Machine` and
proves that the byte-by-byte loop in `examples/wipe.wat` is functionally equivalent to the
`memory.fill` implementation in `examples/wipe_fast.wat`, while both pass the same memory-safety
type contract (`wipeContract`).
-/

namespace WasmCode.Equiv
open WasmCode WasmCode.TypeCheck

/-- Two functions are functionally equivalent under precondition `P` if, for every valid input
    and store, both terminate with the same result stack and identical final store. -/
def FuncEquiv (P : List Nat → Store → Prop) (f1 f2 : Func) : Prop :=
  ∀ (fs : Nat → Option Fn) (args : List Nat) (s : Store), P args s →
    ∃ fuel1 fuel2 r ls1 ls2 s',
      execInstrs fs fuel1 f1.body [] (args ++ List.replicate f1.locals 0) s = .normal r ls1 s' ∧
      execInstrs fs fuel2 f2.body [] (args ++ List.replicate f2.locals 0) s = .normal r ls2 s'

theorem FuncEquiv.symm {P : List Nat → Store → Prop} {f1 f2 : Func}
    (h : FuncEquiv P f1 f2) : FuncEquiv P f2 f1 := by
  intro fs args s hp
  obtain ⟨fuel1, fuel2, r, ls1, ls2, s', h1, h2⟩ := h fs args s hp
  exact ⟨fuel2, fuel1, r, ls2, ls1, s', h2, h1⟩

theorem FuncEquiv.of_spec {P : List Nat → Store → Prop} {f1 f2 : Func}
    (spec : List Nat → Store → List Nat × Store)
    (h1 : ∀ fs args s, P args s →
      ∃ fuel ls, execInstrs fs fuel f1.body [] (args ++ List.replicate f1.locals 0) s =
        .normal (spec args s).1 ls (spec args s).2)
    (h2 : ∀ fs args s, P args s →
      ∃ fuel ls, execInstrs fs fuel f2.body [] (args ++ List.replicate f2.locals 0) s =
        .normal (spec args s).1 ls (spec args s).2) :
    FuncEquiv P f1 f2 := by
  intro fs args s hp
  obtain ⟨fuel1, ls1, e1⟩ := h1 fs args s hp
  obtain ⟨fuel2, ls2, e2⟩ := h2 fs args s hp
  exact ⟨fuel1, fuel2, (spec args s).1, ls1, ls2, (spec args s).2, e1, e2⟩

/-! ## Example: byte-loop `wipe` vs `memory.fill` `wipe_fast` -/

def wipeFastCode : Func :=
  ⟨0, [.localGet 0, .const 0, .localGet 1, .fill]⟩

def wipeContract : Contract :=
  ⟨[.ptr 0, .len 0], 1⟩

theorem wipeCode_typed : checkFunc wipeContract Examples.wipeCode = true := by rfl

theorem wipeFastCode_typed : checkFunc wipeContract wipeFastCode = true := by rfl

def wipePre (args : List Nat) (s : Store) : Prop :=
  ∃ a n, args = [a, n] ∧ a + n ≤ s.size ∧ s.size < 2 ^ 32

theorem wipeFast_run (fs : Nat → Option Fn) (a n : Nat) (s : Store) (ha : a + n ≤ s.size) :
    execInstrs fs 10 wipeFastCode.body [] [a, n] s = .normal [] [a, n] (Examples.wipeStore s a n) := by
  have hw : s.write a (List.replicate n (0 : UInt8)) = some (Examples.wipeStore s a n) := by
    simp only [Store.write, List.length_replicate, ha, ↓reduceIte, Option.some.injEq,
      Examples.wipeStore, Store.mk.injEq, and_true]
    funext x
    split
    · next hx =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      have hlt : x - a < n := by omega
      simp [hlt]
    · rfl
  simp only [wipeFastCode]
  msimp [hw]

theorem wipe_equiv_fast : FuncEquiv wipePre Examples.wipeCode wipeFastCode := by
  intro fs args s ⟨a, n, hargs, ha, hs⟩
  subst hargs
  refine ⟨32 + n, 10, [], [a + n, 0], [a, n], Examples.wipeStore s a n, ?_, ?_⟩
  · simp only [List.replicate_zero, List.append_nil, Examples.wipeCode_eq]
    rw [show 32 + n = (30 + n) + 2 by omega]
    simp only [execInstrs]
    have hloop := Examples.wloop_run fs n a (30 + n + 1) s ha hs (by omega)
    rw [hloop]
  · exact wipeFast_run fs a n s ha

end WasmCode.Equiv
